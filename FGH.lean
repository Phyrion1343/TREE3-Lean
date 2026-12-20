import Phi

/-! Re-run with `lake env lean FGH.lean` to display types and dependencies. -/

#check Tree3.tree3_fgh_linear_finite
#check Tree3.tree3_fgh_linear
#check Tree3.tree3_fgh_linear_window
#check Tree3.vertex_fgh_linear_window
#check Tree3.tree3_fgh_star_below
#check Tree3.tree3_fgh_linear_above
#check Tree3.tree3_fgh_input_range
#check Tree3.tree3_H_strict
#check Tree3.tree3_fgh_linear_order
#check Phi.F_far
#check Phi.linear_gap
#check Phi.cap_eq
#check Phi.step_D
#check Phi.mono_narrow
#check Phi.mono_linear
#check Phi.narrow_miss
#check Phi.cols_wt
#check Phi.Seed.Triple.fine_block
#check Phi.Seed.Triple.exclude_star
#check Phi.Seed.Triple.gate_run
#check Phi.Seed.Triple.star_lower
#check Tree3.tree3_fgh_finite_window
#check Tree3.vertex_fgh_finite_window
#check Tree3.tree3_fgh_inputs
#check Tree3.tree3_fgh_seed_below
#check Tree3.tree3_fgh_finite_above
#check Tree3.tree3_fgh_weak_window
#check Tree3.vertex_fgh_weak_window
#check Tree3.tree3_fgh_weak_above
#check Tree3.tree3_fgh_input_order
#check Phi.Finite.weak_spec
#check Phi.Finite.weak_upper
#check Phi.Address.upper
#check Phi.weak_exact
#check Phi.Pack.reflect
#check Phi.Seed.Legs.long_seed
#check Phi.Seed.Triple.lower_from
#check Tree3.tree3_fgh_window
#check Tree3.vertex_fgh_window
#check Tree3.tree3_fgh_adjacent
#check Tree3.tree3_fgh_refinement
#check Tree3.tree3_fgh_indices
#check Tree3.tree3_fgh_boundary
#check Tree3.tree3_fgh_above_index
#check Tree3.tree3_fgh_triple_below
#check Tree3.tree3_fgh_triple_above
#check Phi.Rate.log_length
#check Phi.Seed.Triple.separates
#check Phi.Seed.Triple.reduce
#check Phi.limit_room
#check Tree3.tree3_fgh_interval
#check Tree3.vertex_fgh_interval
#check Tree3.tree3_fgh_next_lower
#check Tree3.tree3_fgh_below
#check Tree3.tree3_fgh_floor
#check Tree3.tree3_fgh_exclusion
#check Tree3.tree3_fgh_comparison
#check Phi.block_power_eq
#check Phi.VV_eq
#check Phi.Seed.downV
#check Tree3.tree3_fgh_tighter
#check Tree3.tree3_fgh_threshold
#check Tree3.vertex_fgh_tighter
#check Phi.β_eq
#check Phi.multiple_eq
#check Phi.tower_eq
#check Phi.target_lt
#check Tree3.tree3_fgh
#check Tree3.tree3_fgh_strong
#check Tree3.vertex_fgh
#check Phi.φ_enumerates
#check Phi.φ_range
#check Phi.φ_zero
#check Phi.φ_unit
#check Phi.common_iff
#check Phi.φω_eq
#check Phi.ordinary_Λ
#check Phi.Λ_nf
#check Phi.Λ_lim
#check Phi.ordinary_fs
#check Phi.full_spec
#check Phi.fs_max
#check Phi.shortest
#check Phi.op_minimum
#check Phi.f_zero
#check Phi.f_succ
#check Phi.f_lim

#print axioms Tree3.tree3_fgh_linear_finite
#print axioms Tree3.tree3_fgh_linear
#print axioms Tree3.tree3_fgh_linear_window
#print axioms Tree3.vertex_fgh_linear_window
#print axioms Tree3.tree3_fgh_star_below
#print axioms Tree3.tree3_fgh_linear_above
#print axioms Tree3.tree3_fgh_input_range
#print axioms Tree3.tree3_H_strict
#print axioms Tree3.tree3_fgh_linear_order
#print axioms Phi.F_far
#print axioms Phi.linear_gap
#print axioms Phi.cap_eq
#print axioms Phi.step_D
#print axioms Phi.mono_narrow
#print axioms Phi.mono_linear
#print axioms Phi.narrow_miss
#print axioms Phi.cols_wt
#print axioms Phi.Seed.Triple.fine_block
#print axioms Phi.Seed.Triple.exclude_star
#print axioms Phi.Seed.Triple.gate_run
#print axioms Phi.Seed.Triple.star_lower
#print axioms Tree3.tree3_fgh_finite_window
#print axioms Tree3.vertex_fgh_finite_window
#print axioms Tree3.tree3_fgh_inputs
#print axioms Tree3.tree3_fgh_seed_below
#print axioms Tree3.tree3_fgh_finite_above
#print axioms Tree3.tree3_fgh_weak_window
#print axioms Tree3.vertex_fgh_weak_window
#print axioms Tree3.tree3_fgh_weak_above
#print axioms Tree3.tree3_fgh_input_order
#print axioms Phi.Finite.weak_spec
#print axioms Phi.Finite.weak_upper
#print axioms Phi.Address.upper
#print axioms Phi.weak_exact
#print axioms Phi.Pack.reflect
#print axioms Phi.Seed.Legs.long_seed
#print axioms Phi.Seed.Triple.lower_from
#print axioms Tree3.tree3_fgh_window
#print axioms Tree3.vertex_fgh_window
#print axioms Tree3.tree3_fgh_adjacent
#print axioms Tree3.tree3_fgh_refinement
#print axioms Tree3.tree3_fgh_indices
#print axioms Tree3.tree3_fgh_boundary
#print axioms Tree3.tree3_fgh_above_index
#print axioms Tree3.tree3_fgh_triple_below
#print axioms Tree3.tree3_fgh_triple_above
#print axioms Phi.Rate.log_length
#print axioms Phi.Seed.Triple.separates
#print axioms Phi.Seed.Triple.reduce
#print axioms Phi.limit_room
#print axioms Tree3.tree3_fgh_interval
#print axioms Tree3.vertex_fgh_interval
#print axioms Tree3.tree3_fgh_next_lower
#print axioms Tree3.tree3_fgh_below
#print axioms Tree3.tree3_fgh_floor
#print axioms Tree3.tree3_fgh_exclusion
#print axioms Tree3.tree3_fgh_comparison
#print axioms Phi.block_power_eq
#print axioms Phi.VV_eq
#print axioms Phi.Seed.downV
#print axioms Tree3.tree3_fgh_tighter
#print axioms Tree3.tree3_fgh_threshold
#print axioms Tree3.vertex_fgh_tighter
#print axioms Phi.β_eq
#print axioms Phi.multiple_eq
#print axioms Phi.tower_eq
#print axioms Phi.target_lt
#print axioms Tree3.tree3_fgh
#print axioms Tree3.tree3_fgh_strong
#print axioms Tree3.vertex_fgh
#print axioms Phi.φ_enumerates
#print axioms Phi.φ_range
#print axioms Phi.φ_zero
#print axioms Phi.φ_unit
#print axioms Phi.common_iff
#print axioms Phi.φω_eq
#print axioms Phi.ordinary_Λ
#print axioms Phi.Λ_nf
#print axioms Phi.Λ_lim
#print axioms Phi.ordinary_fs
#print axioms Phi.full_spec
#print axioms Phi.fs_max
#print axioms Phi.shortest
#print axioms Phi.op_minimum
#print axioms Phi.f_zero
#print axioms Phi.f_succ
#print axioms Phi.f_lim
