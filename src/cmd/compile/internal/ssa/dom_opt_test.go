// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package ssa

import (
	"fmt"
	"math/bits"
	"math/rand"
	"reflect"
	"testing"

	"cmd/compile/internal/ssa/block"
)

type domTestGraph struct {
	name    string
	n, root int
	edges   [][2]int
}

// 用支配集合交集的不动点独立计算 idom，不依赖 LT 或 DominatorsSimple。
func domTestOracle(g domTestGraph) []int {
	reach := uint64(1) << g.root
	for {
		old := reach
		for _, e := range g.edges {
			if reach&(uint64(1)<<e[0]) != 0 {
				reach |= uint64(1) << e[1]
			}
		}
		if old == reach {
			break
		}
	}
	dom := make([]uint64, g.n)
	for v := range dom {
		if reach&(uint64(1)<<v) != 0 {
			dom[v] = reach
		}
	}
	dom[g.root] = uint64(1) << g.root
	for {
		next := append([]uint64(nil), dom...)
		changed := false
		for v := range dom {
			if v == g.root || reach&(uint64(1)<<v) == 0 {
				continue
			}
			x := reach
			for _, e := range g.edges {
				if e[1] == v && reach&(uint64(1)<<e[0]) != 0 {
					x &= dom[e[0]]
				}
			}
			x |= uint64(1) << v
			next[v] = x
			changed = changed || x != dom[v]
		}
		dom = next
		if !changed {
			break
		}
	}
	want := make([]int, g.n)
	for v := range want {
		want[v] = -1
		if v == g.root || reach&(uint64(1)<<v) == 0 {
			continue
		}
		strict := dom[v] &^ (uint64(1) << v)
		for s := strict; s != 0; s &= s - 1 {
			d := bits.TrailingZeros64(s)
			if (strict&^(uint64(1)<<d))&^dom[d] == 0 {
				if want[v] != -1 {
					panic("oracle idom 不唯一")
				}
				want[v] = d
			}
		}
		if want[v] == -1 {
			panic("oracle 缺少 idom")
		}
	}
	return want
}

// 独立重排前驱和后继，同时维护 Edge.I；改变块分配顺序并加入 ID 空洞。
func domTestFunc(c *Cache, g domTestGraph, order int) (*Func, []*Block) {
	c.Reset()
	f := &Func{Cache: c}
	bs := make([]*Block, g.n)
	for k := 0; k < g.n; k++ {
		v := k
		if order&1 != 0 {
			v = (k + 1) % g.n
		}
		if order&2 != 0 {
			v = g.n - 1 - v
		}
		if order == 3 {
			f.NewBlock(block.BlockPlain)
			f.Blocks = f.Blocks[:len(f.Blocks)-1]
		}
		bs[v] = f.NewBlock(block.BlockPlain)
	}
	f.Entry = bs[g.root]
	for _, e := range g.edges {
		bs[e[0]].AddEdgeTo(bs[e[1]])
	}
	for _, b := range bs {
		if order&1 != 0 {
			for i, j := 0, len(b.Preds)-1; i < j; i, j = i+1, j-1 {
				b.Preds[i], b.Preds[j] = b.Preds[j], b.Preds[i]
			}
			for i, e := range b.Preds {
				e.B.Succs[e.I].I = i
			}
		}
	}
	for _, b := range bs {
		if order&2 != 0 {
			for i, j := 0, len(b.Succs)-1; i < j; i, j = i+1, j-1 {
				b.Succs[i], b.Succs[j] = b.Succs[j], b.Succs[i]
			}
			for i, e := range b.Succs {
				e.B.Preds[e.I].I = i
			}
		}
	}
	return f, bs
}

func domTestCheck(t *testing.T, c *Cache, g domTestGraph, order int, want []int) {
	t.Helper()
	f, bs := domTestFunc(c, g, order)
	for _, b := range bs {
		for i, e := range b.Succs {
			if e.I < 0 || e.I >= len(e.B.Preds) || e.B.Preds[e.I] != (Edge{b, i}) {
				t.Fatal("非法反向边索引")
			}
		}
	}
	logical := make(map[*Block]int, len(bs))
	for i, b := range bs {
		logical[b] = i
	}
	for _, alg := range []struct {
		name string
		fn   func(*Func) []*Block
	}{
		{"LT", Dominators}, {"Simple", DominatorsSimple},
	} {
		got := alg.fn(f)
		if len(got) != f.NumBlocks() {
			t.Fatalf("%s: idom 长度错误", alg.name)
		}
		ids := make([]int, len(bs))
		for i, b := range bs {
			ids[i] = -1
			if got[b.ID] != nil {
				var ok bool
				ids[i], ok = logical[got[b.ID]]
				if !ok {
					t.Fatal("idom 指向其他函数")
				}
			}
		}
		if !reflect.DeepEqual(ids, want) {
			t.Errorf("%s %s order=%d root=%d edges=%v: got=%v want=%v", alg.name, g.name, order, g.root, g.edges, ids, want)
		}
		present := make([]bool, len(got))
		for _, b := range bs {
			present[b.ID] = true
		}
		for i, d := range got {
			if !present[i] && d != nil {
				t.Errorf("%s: ID 空洞 %d 的 idom 非 nil", alg.name, i)
			}
		}
	}
}

func TestDominatorsLocalOptimization(t *testing.T) {
	graphs := []domTestGraph{
		{"single", 1, 0, nil},
		{"linear", 6, 0, [][2]int{{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 5}}},
		{"diamond", 4, 0, [][2]int{{0, 1}, {0, 2}, {1, 3}, {2, 3}}},
		{"cycle", 4, 0, [][2]int{{0, 1}, {1, 2}, {2, 1}, {2, 3}}},
		{"self-loops", 4, 0, [][2]int{{0, 0}, {0, 1}, {1, 1}, {1, 2}, {2, 2}, {2, 3}}},
		{"irreducible", 5, 0, [][2]int{{0, 1}, {0, 2}, {1, 3}, {2, 3}, {3, 1}, {3, 2}, {3, 4}}},
		{"dead-preds", 6, 0, [][2]int{{0, 1}, {1, 2}, {2, 3}, {4, 2}, {5, 4}, {4, 5}}},
		{"duplicate-edges", 5, 0, [][2]int{{0, 1}, {0, 1}, {0, 2}, {1, 3}, {1, 3}, {2, 3}, {2, 3}, {3, 4}, {3, 3}}},
		{"nested-loops", 7, 0, [][2]int{{0, 1}, {1, 2}, {2, 3}, {3, 2}, {3, 4}, {4, 1}, {4, 5}, {5, 5}, {5, 6}}},
		{"parent-other-bucket-members", 6, 0, [][2]int{{0, 1}, {1, 2}, {2, 3}, {1, 4}, {4, 3}, {3, 5}}},
	}
	c := new(Cache)
	cases := 0
	check := func(g domTestGraph) {
		want := domTestOracle(g)
		for order := 0; order < 4; order++ {
			domTestCheck(t, c, g, order, want)
			cases++
		}
	}
	for _, g := range graphs {
		check(g)
	}
	for n := 1; n <= 4; n++ {
		for mask := uint64(0); mask < uint64(1)<<(n*n); mask++ {
			g := domTestGraph{name: fmt.Sprintf("enum-%d-%d", n, mask), n: n}
			for k := 0; k < n*n; k++ {
				if mask&(uint64(1)<<k) != 0 {
					g.edges = append(g.edges, [2]int{k / n, k % n})
				}
			}
			check(g)
		}
	}
	rng := rand.New(rand.NewSource(2026121107))
	for k := 0; k < 2000; k++ {
		n := 2 + rng.Intn(30)
		g := domTestGraph{name: fmt.Sprintf("random-%d", k), n: n, root: rng.Intn(n)}
		prob := []int{4, 12, 35, 75, 95}[k%5]
		for u := 0; u < n; u++ {
			for v := 0; v < n; v++ {
				if rng.Intn(100) < prob {
					g.edges = append(g.edges, [2]int{u, v})
					if rng.Intn(7) == 0 {
						g.edges = append(g.edges, [2]int{u, v})
					}
				}
			}
		}
		rng.Shuffle(len(g.edges), func(i, j int) { g.edges[i], g.edges[j] = g.edges[j], g.edges[i] })
		check(g)
	}
	t.Logf("独立 oracle 与 Simple：%d 个图/邻接顺序组合，随机种子 2026121107", cases)
}

func TestDominatorsHighFanout(t *testing.T) {
	c := new(Cache)
	for _, k := range []int{1, 2, 4, 32, 1000} {
		g := domTestGraph{name: fmt.Sprintf("star-%d", k), n: k + 1, root: k}
		want := make([]int, g.n)
		for v := 0; v < k; v++ {
			g.edges = append(g.edges, [2]int{k, v})
			want[v] = k
		}
		want[k] = -1
		for order := 0; order < 4; order++ {
			domTestCheck(t, c, g, order, want)
		}
	}
}
