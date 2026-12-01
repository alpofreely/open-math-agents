import OMAStatements.S_mo_207384

-- Problem: A subgroup of corank 1 in a free group contains a primitive element?
-- Upstream: formal-conjectures statements/mo-207384.lean:0 (declaration OMA.S_mo_207384.main)
-- Credit: @alpofreely (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Disproof_mo_207384

open Matrix

/-- The affine group `𝔽₇² ⋊ GL₂(𝔽₇)`. -/
structure Aff where
  v : Fin 2 → ZMod 7
  A : GL (Fin 2) (ZMod 7)

lemma Aff.ext {p q : Aff} (hv : p.v = q.v) (hA : p.A = q.A) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact ⟨hv, hA⟩

instance : One Aff where
  one := ⟨0, 1⟩

instance : Mul Aff where
  mul p q := ⟨p.v + p.A.val.mulVec q.v, p.A * q.A⟩

instance : Inv Aff where
  inv p := ⟨-(p.A⁻¹).val.mulVec p.v, p.A⁻¹⟩

@[simp] lemma one_v : (1 : Aff).v = 0 := rfl
@[simp] lemma one_A : (1 : Aff).A = 1 := rfl
@[simp] lemma mul_v (p q : Aff) : (p * q).v = p.v + p.A.val.mulVec q.v := rfl
@[simp] lemma mul_A (p q : Aff) : (p * q).A = p.A * q.A := rfl
@[simp] lemma inv_v (p : Aff) : p⁻¹.v = -(p.A⁻¹).val.mulVec p.v := rfl
@[simp] lemma inv_A (p : Aff) : p⁻¹.A = p.A⁻¹ := rfl

instance : Group Aff where
  mul_assoc p q r := Aff.ext (by
    change p.v + p.A.val.mulVec q.v + (p.A * q.A).val.mulVec r.v =
      p.v + p.A.val.mulVec (q.v + q.A.val.mulVec r.v)
    rw [Units.val_mul, mulVec_add, mulVec_mulVec, add_assoc]) (by simp [mul_assoc])
  one_mul p := Aff.ext (by simp) (by simp)
  mul_one p := Aff.ext (by simp) (by simp)
  inv_mul_cancel p := Aff.ext (by
    change -(p.A⁻¹).val.mulVec p.v + (p.A⁻¹).val.mulVec p.v = 0
    simp) (by simp)

/-- Projection from `Aff` onto its linear part `GL₂(𝔽₇)`. -/
def linPart : Aff →* GL (Fin 2) (ZMod 7) where
  toFun p := p.A
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The swap matrix `[[0, 1], [1, 0]]` in `GL₂(𝔽₇)`. -/
def g0 : GL (Fin 2) (ZMod 7) where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by decide
  inv_val := by decide

/-- The diagonal matrix `[[6, 0], [0, 2]]` in `GL₂(𝔽₇)` (eigenvalues `-1` and `2`, with `2³ = 1`). -/
def g1 : GL (Fin 2) (ZMod 7) where
  val := !![6, 0; 0, 2]
  inv := !![6, 0; 0, 4]
  val_inv := by decide
  inv_val := by decide

/-- The linear representation `α : F(ℕ) → GL₂(𝔽₇)` sending `x₀ ↦ g0` and `xₖ ↦ g1` for `k ≥ 1`. -/
def alpha : FreeGroup ℕ →* GL (Fin 2) (ZMod 7) :=
  FreeGroup.lift fun n => if n = 0 then g0 else g1

/-- The subgroup of `Aff` whose linear part is diagonal with `(0, 0)`-entry `1` and whose
translation vector has `0`-th coordinate `0`. -/
def S : Subgroup Aff where
  carrier := { p | p.v 0 = 0 ∧ p.A.val 0 0 = 1 ∧ p.A.val 0 1 = 0 ∧ p.A.val 1 0 = 0 }
  one_mem' := by simp
  mul_mem' := by
    rintro p q ⟨hpv, hp00, hp01, hp10⟩ ⟨hqv, hq00, hq01, hq10⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hpv, hp00, hp01, hqv]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hp00, hp01, hq00, hq10]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hp00, hp01, hq01]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hp10, hq00, hq10]
  inv_mem' := by
    rintro p ⟨hpv, hp00, hp01, hp10⟩
    have hmul : p.A.val * (p.A⁻¹).val = (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := p.A.mul_inv
    have hmul' : (p.A⁻¹).val * p.A.val = (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := p.A.inv_mul
    have h00 : (p.A⁻¹).val 0 0 = 1 := by
      have := congrFun (congrFun hmul 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hp00, hp01] using this
    have h01 : (p.A⁻¹).val 0 1 = 0 := by
      have := congrFun (congrFun hmul 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hp00, hp01] using this
    have h10 : (p.A⁻¹).val 1 0 = 0 := by
      have := congrFun (congrFun hmul' 1) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hp00, hp10] using this
    refine ⟨?_, h00, h01, h10⟩
    have h01' : ((p.A : Matrix (Fin 2) (Fin 2) (ZMod 7))⁻¹) 0 1 = 0 := by
      simpa using h01
    simp [hpv, h01']

/-- Our counterexample subgroup `H = ⟨xₖ², x₀ xₖ³ x₀⁻¹ | k ≥ 1⟩ ≤ FreeGroup ℕ`. -/
def H : Subgroup (FreeGroup ℕ) :=
  Subgroup.closure
    ({ g | ∃ k : ℕ, 0 < k ∧ g = (FreeGroup.of k) ^ 2 } ∪
     { g | ∃ k : ℕ, 0 < k ∧ g = FreeGroup.of 0 * (FreeGroup.of k) ^ 3 * (FreeGroup.of 0)⁻¹ })

lemma closure_H_union_x0 :
    Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  have hx0 : FreeGroup.of 0 ∈ Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) :=
    Subgroup.subset_closure (Or.inr rfl)
  have hgen : ∀ n : ℕ, FreeGroup.of n ∈
      Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) := by
    intro n
    by_cases hn : n = 0
    · subst hn; exact hx0
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      have hsq : (FreeGroup.of n) ^ 2 ∈
          Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) :=
        Subgroup.subset_closure (Or.inl (Subgroup.subset_closure (Or.inl ⟨n, hpos, rfl⟩)))
      have hconj : FreeGroup.of 0 * (FreeGroup.of n) ^ 3 * (FreeGroup.of 0)⁻¹ ∈
          Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) :=
        Subgroup.subset_closure (Or.inl (Subgroup.subset_closure (Or.inr ⟨n, hpos, rfl⟩)))
      have hcube : (FreeGroup.of n) ^ 3 ∈
          Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) := by
        have h1 : (FreeGroup.of 0)⁻¹ *
            (FreeGroup.of 0 * (FreeGroup.of n) ^ 3 * (FreeGroup.of 0)⁻¹) *
            FreeGroup.of 0 ∈
            Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) :=
          Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hx0) hconj) hx0
        simpa [mul_assoc] using h1
      have hmul : (FreeGroup.of n) ^ 3 * ((FreeGroup.of n) ^ 2)⁻¹ ∈
          Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) :=
        Subgroup.mul_mem _ hcube (Subgroup.inv_mem _ hsq)
      have heq : (FreeGroup.of n) ^ 3 * ((FreeGroup.of n) ^ 2)⁻¹ = FreeGroup.of n := by
        group
      rwa [heq] at hmul
  have htop : ∀ x : FreeGroup ℕ, x ∈ Subgroup.closure (Set.range (FreeGroup.of : ℕ → FreeGroup ℕ)) := by
    intro x
    induction x using FreeGroup.induction_on with
    | C1 => exact Subgroup.one_mem _
    | of a => exact Subgroup.subset_closure ⟨a, rfl⟩
    | inv_of a => exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨a, rfl⟩)
    | mul _ _ hx hy => exact Subgroup.mul_mem _ hx hy
  have hle : Subgroup.closure (Set.range (FreeGroup.of : ℕ → FreeGroup ℕ)) ≤
      Subgroup.closure ((H : Set (FreeGroup ℕ)) ∪ {FreeGroup.of 0}) := by
    rw [Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    exact hgen n
  exact hle (htop w)

lemma sq_mem_S (p : Aff) (hA : p.A = g1) : p ^ 2 ∈ S := by
  have hsq : p ^ 2 = p * p := sq p
  rw [hsq]
  change (p * p).v 0 = 0 ∧ (p * p).A.val 0 0 = 1 ∧ (p * p).A.val 0 1 = 0 ∧ (p * p).A.val 1 0 = 0
  have hAv : p.A.val = !![(6 : ZMod 7), 0; 0, 2] := congrArg Units.val hA
  have h7 : (7 : ZMod 7) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two, hAv]
    calc p.v 0 + 6 * p.v 0 = p.v 0 * 7 := by ring
      _ = 0 := by rw [h7, mul_zero]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hAv]
    decide
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hAv]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hAv]

lemma conj_cube_mem_S (p0 p1 : Aff) (hA0 : p0.A = g0) (hA1 : p1.A = g1) :
    p0 * p1 ^ 3 * p0⁻¹ ∈ S := by
  have hcube : p1 ^ 3 = p1 * p1 * p1 := by rw [pow_succ, pow_two]
  have hA0v : p0.A.val = !![(0 : ZMod 7), 1; 1, 0] := congrArg Units.val hA0
  have hA0inv : (p0.A⁻¹).val = !![(0 : ZMod 7), 1; 1, 0] := by
    rw [hA0]; rfl
  have hA1v : p1.A.val = !![(6 : ZMod 7), 0; 0, 2] := congrArg Units.val hA1
  have h7 : (7 : ZMod 7) = 0 := rfl
  change (p0 * p1 ^ 3 * p0⁻¹).v 0 = 0 ∧
    (p0 * p1 ^ 3 * p0⁻¹).A.val 0 0 = 1 ∧
    (p0 * p1 ^ 3 * p0⁻¹).A.val 0 1 = 0 ∧
    (p0 * p1 ^ 3 * p0⁻¹).A.val 1 0 = 0
  rw [hcube]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_two, hA0v, hA0inv, hA1v]
    have ht : vecHead (vecTail p1.v) = p1.v 1 := rfl
    rw [ht]
    calc p0.v 0 + (p1.v 1 + 2 * p1.v 1 + 2 * 2 * p1.v 1) + -(p0.v 0 * (2 * 2 * 2))
        = p1.v 1 * 7 - p0.v 0 * 7 := by ring
      _ = 0 := by rw [h7]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hA0v, hA0inv, hA1v]
    decide
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hA0v, hA0inv, hA1v]
  · simp [Matrix.mul_apply, Fin.sum_univ_two, hA0v, hA0inv, hA1v]

lemma map_H_le_S (Φ : FreeGroup ℕ →* Aff) (hlin : linPart.comp Φ = alpha) :
    ∀ h ∈ H, Φ h ∈ S := by
  have hle : H ≤ S.comap Φ := by
    rw [H, Subgroup.closure_le]
    rintro _ (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · change Φ ((FreeGroup.of k) ^ 2) ∈ S
      rw [map_pow]
      apply sq_mem_S
      have := DFunLike.congr_fun hlin (FreeGroup.of k)
      simpa [linPart, alpha, Nat.ne_of_gt hk] using this
    · change Φ (FreeGroup.of 0 * (FreeGroup.of k) ^ 3 * (FreeGroup.of 0)⁻¹) ∈ S
      simp only [map_mul, map_pow, map_inv]
      apply conj_cube_mem_S
      · have := DFunLike.congr_fun hlin (FreeGroup.of 0)
        simpa [linPart, alpha] using this
      · have := DFunLike.congr_fun hlin (FreeGroup.of k)
        simpa [linPart, alpha, Nat.ne_of_gt hk] using this
  intro h hh
  exact hle hh

end OMA.Disproof_mo_207384

open OMA.Disproof_mo_207384 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207384.main) := by
  intro hmain
  obtain ⟨ι, b, i₀, hi₀⟩ := hmain H closure_H_union_x0
  classical
  let f : ι → Aff := fun i =>
    if i = i₀ then ⟨![1, 0], alpha (b i)⟩ else ⟨0, alpha (b i)⟩
  let Φ : FreeGroup ℕ →* Aff := b.lift f
  have hΦb : ∀ i : ι, Φ (b i) = f i := fun i => by
    simp [Φ]
  have hlin : linPart.comp Φ = alpha := by
    have hcomp : (linPart.comp Φ).comp b.repr.symm.toMonoidHom =
        alpha.comp b.repr.symm.toMonoidHom := by
      apply FreeGroup.ext_hom
      intro i
      change linPart (Φ (b i)) = alpha (b i)
      rw [hΦb i]
      by_cases h : i = i₀ <;> simp [f, h, linPart]
    apply MonoidHom.ext
    intro w
    have := DFunLike.congr_fun hcomp (b.repr w)
    simpa using this
  have hmem : Φ (b i₀) ∈ S := map_H_le_S Φ hlin (b i₀) hi₀
  have hv0 : (Φ (b i₀)).v 0 = 0 := hmem.1
  rw [hΦb i₀] at hv0
  simp [f] at hv0
  exact absurd hv0 (by decide)
