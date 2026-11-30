import OMAReductions.R_Erdos1029_erdos_1029_R3
import Mathlib

-- Reduction Erdos1029.erdos_1029.R3.H2.R1 of step Erdos1029.erdos_1029.R3.H2
-- Credit: @alpofreely

/-!
# Pure Graph-Amplification and Asymmetric Alteration Reduction for `Erdos1029.erdos_1029.R3.H2`

Reduces `Erdos1029.erdos_1029.R3.H2` (`∀ᶠ k, 2^(1/4) * R(k + 1, k) ≤ R(k + 1, k + 1)`) by
completely eliminating `SimpleGraph.classicalRamsey` from the open combinatorial target:

* `H1` (Critical Witness Existence + Asymmetric Clique-Alteration Theorem for `classicalRamsey`,
  standalone provable theorem):
  (1) for all `a, b ≥ 1`, `1 ≤ classicalRamsey a b` and there exists a `(K_a, K_b)`-free witness
  graph on `classicalRamsey a b - 1` vertices;
  (2) any graph on `Fin M` whose red `a`-cliques and blue `b`-cliques total at most `B` proves
  `M - B < classicalRamsey a b`.
* `H2` (Pure Graph-Theoretic `2^(1/4)`-Amplification Operator):
  eventually for all `k`, given any `(K_{k+1}, K_k)`-free graph `H` on `Fin N`, there exist
  `M, B` and a graph `G` on `Fin M` with at most `B` monochromatic `(k + 1)`-cliques such that
  `2^(1/4) * (N + 1) ≤ (M - B) + 1`.
  Lossless: any `(K_{k+1}, K_{k+1})`-free graph on `R(k + 1, k + 1) - 1` vertices satisfies `H2`
  with `B = 0`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R3_H2_R1

open Filter Finset SimpleGraph
open scoped Classical

/-- Critical Witness Existence and Asymmetric Clique-Alteration Theorem for `classicalRamsey`:
(1) for all `a, b ≥ 1`, `1 ≤ classicalRamsey a b` and a `(K_a, K_b)`-free graph exists on
`classicalRamsey a b - 1` vertices;
(2) any graph `G` on `Fin M` with at most `B` total red `a`-cliques and blue `b`-cliques
witnesses `M - B < classicalRamsey a b`. -/
def H1 : Prop :=
  (∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    1 ≤ SimpleGraph.classicalRamsey a b ∧
    ∃ H : SimpleGraph (Fin (SimpleGraph.classicalRamsey a b - 1)),
      H.CliqueFree a ∧ Hᶜ.CliqueFree b) ∧
  (∀ (M B a b : ℕ) (G : SimpleGraph (Fin M)),
    1 ≤ a → 1 ≤ b →
    (((Finset.univ : Finset (Fin M)).powersetCard a).filter
      (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
    (((Finset.univ : Finset (Fin M)).powersetCard b).filter
      (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B →
    M - B < SimpleGraph.classicalRamsey a b)

/-- Pure Graph-Theoretic `2^(1/4)`-Amplification Operator (no mention of `classicalRamsey`):
eventually for all `k`, any `(K_{k+1}, K_k)`-free graph `H` on `Fin N` can be amplified to a
graph `G` on `Fin M` with at most `B` monochromatic `(k + 1)`-cliques satisfying
`Real.sqrt (Real.sqrt 2) * (N + 1) ≤ (M - B) + 1`. -/
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    ∀ (N : ℕ) (H : SimpleGraph (Fin N)),
      H.CliqueFree (k + 1) → Hᶜ.CliqueFree k →
      ∃ (M B : ℕ) (G : SimpleGraph (Fin M)),
        Real.sqrt (Real.sqrt 2) * ((N + 1 : ℕ) : ℝ) ≤ ((M - B : ℕ) : ℝ) + 1 ∧
        (((Finset.univ : Finset (Fin M)).powersetCard (k + 1)).filter
          (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)))).card +
        (((Finset.univ : Finset (Fin M)).powersetCard (k + 1)).filter
          (fun S : Finset (Fin M) => Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R3.H2 := by
  rintro ⟨hWit, hAlt⟩ hAmp
  filter_upwards [hAmp, eventually_ge_atTop 1] with k hkAmp hk1
  obtain ⟨hRpos, H, hH1, hH2⟩ := hWit (k + 1) k (by omega) hk1
  obtain ⟨M, B, G, hscale, hbad⟩ :=
    hkAmp (SimpleGraph.classicalRamsey (k + 1) k - 1) H hH1 hH2
  have hsub : SimpleGraph.classicalRamsey (k + 1) k - 1 + 1 =
      SimpleGraph.classicalRamsey (k + 1) k := by omega
  rw [hsub] at hscale
  have hlt : M - B < SimpleGraph.classicalRamsey (k + 1) (k + 1) :=
    hAlt M B (k + 1) (k + 1) G (by omega) (by omega) hbad
  have hle : ((M - B : ℕ) : ℝ) + 1 ≤ (SimpleGraph.classicalRamsey (k + 1) (k + 1) : ℝ) := by
    exact_mod_cast (show M - B + 1 ≤ SimpleGraph.classicalRamsey (k + 1) (k + 1) by omega)
  exact hscale.trans hle

end OMA.R_Erdos1029_erdos_1029_R3_H2_R1
