import Tree3.Specification
import Tree3.Mersenne

/-!
Main statements and their dependencies. The proof needs no external packages.
-/
open Tree3
#check Tree3.V.emb_iff
#check Tree3.V.emb_iff_induced
#check Tree3.V.size_vertices
#check Tree3.vertex_reach_iff
#check Tree3.vertex_result
#check Tree3.exists_tree3
#check Tree3.tree3_spec
#check Tree3.decimal
#check Tree3.Comb.K_exact
#check Tree3.Binary.codec_exists
#check Tree3.restricted_suffix
#check Tree3.shape
#check Tree3.tree3_mersenne_shape
#check Tree3.tree3_mersenne
#check Tree3.tree3_composite
#check Tree3.tree3_mod
#check Tree3.final_result
#check Tree3.mod_of_maximum

#print axioms Tree3.kruskal
#print axioms Tree3.exists_tree3
#print axioms Tree3.tree3_spec
#print axioms Tree3.Emb.reverse_equal
#print axioms Tree3.Grid.upper1
#print axioms Tree3.Grid.upper2
#print axioms Tree3.Grid.upper3
#print axioms Tree3.Grid.lower1
#print axioms Tree3.Grid.lower2
#print axioms Tree3.Grid.lower3
#print axioms Tree3.Comb.Q_upper
#print axioms Tree3.Comb.K_exact
#print axioms Tree3.Comb.K_shape
#print axioms Tree3.Comb.outside_trim
#print axioms Tree3.Records.interleave
#print axioms Tree3.Records.no_triple
#print axioms Tree3.Binary.rank_bound
#print axioms Tree3.Binary.table_reflect
#print axioms Tree3.Binary.Spine.reflect
#print axioms Tree3.Binary.codec_exists
#print axioms Tree3.Binary.Codec.copy_reflect
#print axioms Tree3.Binary.early_impossible
#print axioms Tree3.Binary.barred
#print axioms Tree3.restricted_suffix
#print axioms Tree3.seed_of_skeleton
#print axioms Tree3.stage_of_seed
#print axioms Tree3.sparse_of_stage
#print axioms Tree3.frontier_of_sparse
#print axioms Tree3.shape_of_frontier
#print axioms Tree3.certificate
#print axioms Tree3.fixed
#print axioms Tree3.tower_stable
#print axioms Tree3.decimal
#print axioms Tree3.Restrictions.bounded
#print axioms Tree3.Book.word_bounded
#print axioms Tree3.Book.good_code
#print axioms Tree3.Book.inside
#print axioms Tree3.Measure.keep
#print axioms Tree3.Measure.score_order
#print axioms Tree3.extract_pair
#print axioms Tree3.extract_triple
#print axioms Tree3.skeleton
#print axioms Tree3.shape
#print axioms Tree3.tree3_mersenne_shape
#print axioms Tree3.tree3_mersenne
#print axioms Tree3.tree3_composite
#print axioms Tree3.tree3_mod
#print axioms Tree3.final_result
#print axioms Tree3.mod_of_maximum
#print axioms Tree3.V.emb_iff
#print axioms Tree3.V.emb_iff_induced
#print axioms Tree3.V.lca_greatest
#print axioms Tree3.V.nodup_vertices
#print axioms Tree3.V.mem_vertices
#print axioms Tree3.V.size_vertices
#print axioms Tree3.V.bijective_of_size
#print axioms Tree3.vertex_reach_iff
#print axioms Tree3.vertex_result
