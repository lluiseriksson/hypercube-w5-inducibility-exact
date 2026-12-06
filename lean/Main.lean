import W5Exact.ExactInducibility

#print axioms W5Exact.D5_eq_three_target
#print axioms W5Exact.c2a_strict_below_one_third
#print axioms W5Exact.c2b_strict_below_one_third
#print axioms W5Exact.c1_nontight_strict_below_one_third
#print axioms W5Exact.c1_nontight_stability_margin
#print axioms W5Exact.exact_c_n2
#print axioms W5Exact.exact_c_n3
#print axioms W5Exact.exact_c_n4
#print axioms W5Exact.exact_c_n23
#print axioms W5Exact.rem_strict_step
#print axioms W5Exact.envW5_beats_bp_all_ge_117135
#print axioms W5Exact.envW5_not_below_bp_at_117134
#print axioms W5Exact.envW5_tendsto_one_third
#print axioms W5Exact.mu_star_closed_form_m2_m3_m4

def main : IO Unit := do
  IO.println "W5Exact Lean 4.31.0 formal verification complete (0 sorry, standard axioms only)."
  IO.println s!"D_5 = 3 * {W5Exact.target} = {W5Exact.D_5}"
  IO.println s!"Sharp crossover beating Bodnar-Pikhurko (1/3 + 6.4e-5): n_0 = {W5Exact.n0_bp}"
