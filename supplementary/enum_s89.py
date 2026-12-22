"""Exhaustive enumeration of ALL connected simple graphs on s = 8 and s = 9 vertices
with max degree <= 3 and at most one vertex of degree 3.
Verifies:
  1. |E| <= s for every such graph (also checks every valid degree sequence).
  2. Every such graph is isomorphic to one of the 4 shapes (path, cycle, three arms, cycle-tail).
  3. The common-neighbor graph K has <= 2 components and max degree <= 2 (no branch) or <= 3 (one branch).
  4. Vertex deletion increases component count by at most max(deg-1, -1).
Also checks ALL connected unicyclic graphs on s = 8, 9 with max degree <= 3 (even with multiple deg-3 vertices!)
to stress K having <= 2 components.
"""
import sys
from itertools import combinations, permutations
import networkx as nx

if not __debug__:
    raise RuntimeError("Assertions required. Run without -O or -OO.")

def build_4_shapes(s):
    shapes = []
    shapes.append(("path", nx.path_graph(s)))
    if s >= 3:
        shapes.append(("cycle", nx.cycle_graph(s)))
    for g in range(3, s):
        ct = nx.path_graph(s)
        ct.add_edge(g - 1, 0)
        shapes.append(("cycle-tail", ct))
    for a in range(1, s):
        for b in range(a, s):
            c = s - 1 - a - b
            if c >= b:
                ta = nx.Graph()
                nxt = 1
                for length in (a, b, c):
                    ta.add_edge(0, nxt)
                    for i in range(nxt, nxt + length - 1):
                        ta.add_edge(i, i + 1)
                    nxt += length
                shapes.append(("three arms", ta))
    return shapes

def check_K(H, strict_deg_bound=True):
    K = nx.Graph()
    K.add_nodes_from(H.nodes())
    nbrs = {v: set(H.neighbors(v)) for v in H.nodes()}
    nodes = list(H.nodes())
    for i in range(len(nodes)):
        for j in range(i + 1, len(nodes)):
            u, v = nodes[i], nodes[j]
            if nbrs[u] & nbrs[v]:
                K.add_edge(u, v)
    c0 = nx.number_connected_components(K)
    assert c0 <= 2, (list(H.edges()), c0)
    if strict_deg_bound:
        degs = [d for _, d in H.degree()]
        maxdK = max(dict(K.degree()).values())
        if max(degs) <= 2:
            assert maxdK <= 2, (list(H.edges()), maxdK)
        else:
            assert maxdK <= 3, (list(H.edges()), maxdK)
        for v in K.nodes():
            dv = K.degree(v)
            K2 = K.copy()
            K2.remove_node(v)
            c1 = nx.number_connected_components(K2)
            assert c1 - c0 <= (dv - 1 if dv >= 1 else -1)

def enumerate_unicyclic_maxdeg3(s):
    """Enumerate ALL non-isomorphic connected unicyclic graphs on s vertices with max degree <= 3.
    Every unicyclic graph consists of a cycle C_g (3 <= g <= s) with a rooted tree attached to each cycle vertex
    such that total vertices = s and every vertex has degree <= 3 (so each cycle vertex has <= 1 child root,
    and every non-cycle vertex has <= 2 children!).
    """
    # Generate all rooted trees of size k >= 1 where root has degree <= 2 (children <= 2) and all vertices have deg <= 3 (children <= 2)
    # Wait: a cycle vertex has 2 cycle neighbors, so it can have AT MOST 1 child subtree (of size >= 0)!
    # And the root of that child subtree has 1 edge to the cycle vertex, so it can have AT MOST 2 children!
    # Every deeper node has 1 edge to its parent, so it can have AT MOST 2 children!
    # So the attached forest at each cycle vertex is either empty or a rooted binary tree!
    binary_trees = {0: [None]}  # None = empty
    def canon_bt(node):
        if node is None:
            return ()
        children = sorted(canon_bt(c) for c in node)
        return tuple(children)
    # Build rooted binary trees of size k = 1..s-3
    by_size = {}
    for k in range(1, s - 2):
        found = set()
        # 0 children (k=1)
        if k == 1:
            found.add(())
        else:
            # 1 child of size k-1
            for t1 in by_size[k - 1]:
                found.add((t1,))
            # 2 children of sizes a + b = k - 1, a <= b, a >= 1
            for a in range(1, k - 1):
                b = k - 1 - a
                if b < a:
                    continue
                for t1 in by_size[a]:
                    for t2 in by_size[b]:
                        found.add(tuple(sorted((t1, t2))))
        by_size[k] = sorted(found)

    def add_bt(G, parent, bt_tuple, nxt):
        # Adds a node attached to parent, recursively adding children
        node = nxt[0]
        nxt[0] += 1
        G.add_edge(parent, node)
        for ch in bt_tuple:
            add_bt(G, node, ch, nxt)

    # Now iterate over cycle lengths g in 3..s and compositions of (s - g) into g parts >= 0, modulo dihedral group D_g
    # Actually just pick canonical tuple of g (size, tree_idx) under dihedral rotation/reflection!
    results = []
    seen_canon = set()
    for g in range(3, s + 1):
        rem = s - g
        def gen_parts(idx, left, cur):
            if idx == g:
                if left == 0:
                    yield tuple(cur)
                return
            for k in range(left + 1):
                cur.append(k)
                yield from gen_parts(idx + 1, left - k, cur)
                cur.pop()
        for sizes in gen_parts(0, rem, []):
            # dihedral canonical check on sizes first to prune fast
            rots = [sizes[i:] + sizes[:i] for i in range(g)]
            revs = [r[::-1] for r in rots]
            if sizes != min(rots + revs):
                continue
            # choose tree at each position with size > 0; wrap as (sz, tree) so tuples compare cleanly
            opts = [[(0, ())] if sz == 0 else [(sz, t) for t in by_size[sz]] for sz in sizes]
            from itertools import product
            for trees in product(*opts):
                t_rots = [trees[i:] + trees[:i] for i in range(g)]
                t_revs = [r[::-1] for r in t_rots]
                if trees != min(t_rots + t_revs):
                    continue
                G = nx.cycle_graph(g)
                nxt = [g]
                for i in range(g):
                    if trees[i][0] > 0:
                        add_bt(G, i, trees[i][1], nxt)
                assert len(G) == s and G.number_of_edges() == s and nx.is_connected(G), (s, g, sizes, trees, len(G), G.number_of_edges())
                assert max(d for _, d in G.degree()) <= 3
                results.append(G)
    return results

def enumerate_all_matching_by_edge_addition(s):
    """Independently prove NO graph with |E| >= s+1 exists with <=1 deg-3 vertex and max deg <= 3,
    by checking ALL integer degree sequences on s vertices in {1,2,3} with count(3) <= 1.
    Also verify ALL trees + ALL unicyclic graphs with max deg <= 3 (all deg-3 counts!) on s = 8, 9!
    """
    max_edge_sum = 3 + 2 * (s - 1)
    assert max_edge_sum // 2 == s
    # Verify explicitly via degree sequence scan
    valid_ds = []
    for c3 in (0, 1):
        for c1 in range(s - c3 + 1):
            c2 = s - c3 - c1
            ds = [1] * c1 + [2] * c2 + [3] * c3
            esum = sum(ds)
            if esum % 2 != 0:
                continue
            m = esum // 2
            if m < s - 1:
                continue
            assert m in (s - 1, s)
            valid_ds.append((m, tuple(ds)))
    return valid_ds

def main():
    for s in (8, 9):
        print(f"=== s = {s} ===")
        valid_ds = enumerate_all_matching_by_edge_addition(s)
        print(f"  Valid connected deg-seqs (Delta<=3, #deg3<=1): {valid_ds}")
        target_shapes = build_4_shapes(s)

        # 1. All trees on s vertices (no degree restriction for K check; strict check if <=1 deg-3)
        trees = list(nx.nonisomorphic_trees(s))
        t_match = 0
        for T in trees:
            degs = [d for _, d in T.degree()]
            strict = max(degs) <= 2 or (max(degs) == 3 and degs.count(3) == 1)
            check_K(T, strict_deg_bound=strict)
            if strict:
                assert any(nx.is_isomorphic(T, sh) for _, sh in target_shapes), f"MISSING TREE s={s}: {list(T.edges())}"
                t_match += 1

        # 2. All unicyclic graphs on s vertices with max deg <= 3!
        uni = enumerate_unicyclic_maxdeg3(s)
        # Deduplicate up to graph isomorphism (just in case)
        u_match = 0
        u_deg3_multi = 0
        for G in uni:
            degs = [d for _, d in G.degree()]
            strict = max(degs) <= 2 or (max(degs) == 3 and degs.count(3) == 1)
            check_K(G, strict_deg_bound=strict)
            if strict:
                assert any(nx.is_isomorphic(G, sh) for _, sh in target_shapes), f"MISSING UNICYCLIC s={s}: {list(G.edges())}"
                u_match += 1
            else:
                u_deg3_multi += 1

        # 3. Also test adding ANY extra edge to a unicyclic graph? Wait: adding an edge makes |E|=s+1,
        # which ALWAYS forces >=2 vertices of degree >=3! Verify on all matching shapes!
        for name, sh in target_shapes:
            for u, v in nx.non_edges(sh):
                G2 = sh.copy()
                G2.add_edge(u, v)
                degs = [d for _, d in G2.degree()]
                if sh.number_of_edges() == s:
                    assert max(degs) >= 4 or sum(d >= 3 for d in degs) >= 2
                elif max(degs) <= 2 or (max(degs) == 3 and degs.count(3) == 1):
                    assert any(nx.is_isomorphic(G2, tsh) for _, tsh in target_shapes)
                check_K(G2, strict_deg_bound=False)

        # Verify every target shape was actually hit!
        expected_hits = len(target_shapes)
        assert t_match + u_match == expected_hits, (s, t_match, u_match, expected_hits)
        print(f"  All {len(trees)} trees + all {len(uni)} maxdeg<=3 unicyclic graphs checked! (strict matches: {t_match} trees + {u_match} unicyclic = {expected_hits} exact 4-shapes; extra {u_deg3_multi} multi-branch unicyclic graphs also pass K<=2 comps)")

    # Bonus: check ALL non-isomorphic connected graphs on s=8 with maxdeg<=3 and |E|<=8 by confirming our unicyclic enumeration matches exact known counts?
    # Let's check s=4,5,6,7 against graph_atlas_g() to validate enumerate_unicyclic_maxdeg3 has NO bugs!
    print("=== Self-check enumerate_unicyclic_maxdeg3 against graph_atlas_g() for s=3..7 ===")
    for s in range(3, 8):
        atlas_uni = [
            g for g in nx.graph_atlas_g()
            if len(g) == s and nx.is_connected(g) and g.number_of_edges() == s and max(d for _, d in g.degree()) <= 3
        ]
        enum_uni = enumerate_unicyclic_maxdeg3(s)
        # Check exact bijection up to isomorphism!
        assert len(enum_uni) == len(atlas_uni), (s, len(enum_uni), len(atlas_uni))
        for g in atlas_uni:
            assert any(nx.is_isomorphic(g, h) for h in enum_uni), (s, list(g.edges()))
        print(f"  s={s}: EXACT bijection with atlas ({len(enum_uni)} unicyclic maxdeg<=3 graphs)!")

if __name__ == "__main__":
    main()
