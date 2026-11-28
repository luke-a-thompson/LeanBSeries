import BSeries.LieButcher.CommutatorFreeCompose
import BSeries.LieButcher.CommutatorFreeOrder
import BSeries.LieButcher.WilliamsonOrderTransfer
import BSeries.Numerics.AntisymStageBound

/-!
# Antisymmetric order transfer for Williamson 2N schemes

The roundtrip `Φ_{-h} ∘ Φ_h` of a Williamson 2N scheme is itself a
Williamson 2N scheme (`LowStorage.append` of the negated scheme and the
scheme), so its Lie–Butcher coefficients are universal homogeneous
polynomials in its classical weights. If the scheme has classical
antisymmetric order `m`, those weights vanish through order `m`, so the
symmetric defect of the commutator-free lift vanishes through order `m`.
-/

namespace BSeries

open HopfAlgebras

namespace RungeKutta.LowStorage

variable {R : Type*} [Field R] {s t : ℕ}

/-- Run `ls₁` and then `ls₂`, resetting the register at the junction. -/
def append (ls₁ : LowStorage s R) (ls₂ : LowStorage t R) : LowStorage (s + t) R where
  A := Fin.append ls₁.A fun j => if (j : ℕ) = 0 then 0 else ls₂.A j
  B := Fin.append ls₁.B ls₂.B

variable (ls₁ : LowStorage s R) (ls₂ : LowStorage t R)

omit [Field R] in
theorem _root_.BSeries.CommutatorFreeMethod.ext' {ι : Type*}
    {cf cf' : CommutatorFreeMethod ι R} (h₁ : cf.stageExps = cf'.stageExps)
    (h₂ : cf.stepExps = cf'.stepExps) : cf = cf' := by
  cases cf; cases cf'; cases h₁; cases h₂; rfl

@[simp] theorem append_A_castAdd (i : Fin s) : (ls₁.append ls₂).A (Fin.castAdd t i) = ls₁.A i := by
  simp [append]

@[simp] theorem append_A_natAdd (j : Fin t) :
    (ls₁.append ls₂).A (Fin.natAdd s j) = if (j : ℕ) = 0 then 0 else ls₂.A j := by
  simp [append]

@[simp] theorem append_B_castAdd (i : Fin s) : (ls₁.append ls₂).B (Fin.castAdd t i) = ls₁.B i := by
  simp [append]

@[simp] theorem append_B_natAdd (j : Fin t) : (ls₁.append ls₂).B (Fin.natAdd s j) = ls₂.B j := by
  simp [append]

private theorem appendA_of_lt {k : ℕ} (hk : k < s) :
    (if h : k < s + t then (ls₁.append ls₂).A ⟨k, h⟩ else 1) =
      if h : k < s then ls₁.A ⟨k, h⟩ else 1 := by
  rw [dite_eq_left (by omega), dite_eq_left hk]
  exact append_A_castAdd ls₁ ls₂ ⟨k, hk⟩

private theorem appendA_of_gt {k : ℕ} (hk : s < k) :
    (if h : k < s + t then (ls₁.append ls₂).A ⟨k, h⟩ else 1) =
      if h : k - s < t then ls₂.A ⟨k - s, h⟩ else 1 := by
  by_cases h : k < s + t
  · have h' : k - s < t := by omega
    rw [dite_eq_left h, dite_eq_left h',
      show (⟨k, h⟩ : Fin (s + t)) = Fin.natAdd s ⟨k - s, h'⟩ from
        Fin.ext (by simp only [Fin.val_natAdd]; omega)]
    refine (append_A_natAdd ls₁ ls₂ ⟨k - s, h'⟩).trans (ite_eq_right ?_)
    change ¬ k - s = 0
    omega
  · rw [dite_eq_right h, dite_eq_right (by omega)]

private theorem prodA_append_of_lt {j l : ℕ} (hl : l < s) :
    (ls₁.append ls₂).prodA j l = ls₁.prodA j l :=
  Finset.prod_congr rfl fun k hk => appendA_of_lt ls₁ ls₂ (by simp at hk; omega)

private theorem prodA_append_add (j l : ℕ) :
    (ls₁.append ls₂).prodA (s + j) (s + l) = ls₂.prodA j l := by
  rw [prodA, prodA, show s + j + 1 = j + 1 + s by omega, show s + l + 1 = l + 1 + s by omega,
    ← Finset.prod_Ico_add']
  refine Finset.prod_congr rfl fun k hk => ?_
  simp only [Finset.mem_Ico] at hk
  rw [appendA_of_gt ls₁ ls₂ (by omega), Nat.add_sub_cancel]

private theorem prodA_append_cross {j l : ℕ} (hj : j < s) (hl : l < t) :
    (ls₁.append ls₂).prodA j (s + l) = 0 := by
  refine Finset.prod_eq_zero (i := s) (by simp; omega) ?_
  rw [dite_eq_left (by omega)]
  exact (append_A_natAdd ls₁ ls₂ ⟨0, by omega⟩).trans (ite_eq_left rfl)

private theorem castAdd_le_castAdd_iff' (i j : Fin s) :
    Fin.castAdd t i ≤ Fin.castAdd t j ↔ i ≤ j :=
  Iff.rfl

theorem beta_append_castAdd (m : Fin s) :
    (ls₁.append ls₂).beta (Fin.castAdd t m) = CommutatorFreeMethod.inlComb (ls₁.beta m) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [beta, CommutatorFreeMethod.inlComb, Fin.append_left, castAdd_le_castAdd_iff',
      Fin.val_castAdd, prodA_append_of_lt ls₁ ls₂ m.isLt, append_B_castAdd]
  · simp only [CommutatorFreeMethod.inlComb, Fin.append_right, Pi.zero_apply]
    exact beta_eq_zero_of_lt _ (by rw [Fin.lt_def]; simp; omega)

theorem beta_append_natAdd (m : Fin t) :
    (ls₁.append ls₂).beta (Fin.natAdd s m) = CommutatorFreeMethod.inrComb (ls₂.beta m) := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [beta, CommutatorFreeMethod.inrComb, Fin.append_left, Pi.zero_apply,
      Fin.val_castAdd, Fin.val_natAdd, prodA_append_cross ls₁ ls₂ j.isLt m.isLt]
    simp
  · simp only [beta, CommutatorFreeMethod.inrComb, Fin.append_right, Fin.natAdd_le_natAdd_iff,
      Fin.val_natAdd, prodA_append_add, append_B_natAdd]

private theorem finRange_add :
    List.finRange (s + t) =
      (List.finRange s).map (Fin.castAdd t) ++ (List.finRange t).map (Fin.natAdd s) := by
  simp only [← List.ofFn_id, List.ofFn_add, List.map_ofFn]
  rfl

/-- The lift of a concatenated scheme is the composition of the lifts. -/
theorem toCommutatorFree_append :
    (ls₁.append ls₂).toCommutatorFree =
      ls₁.toCommutatorFree.compose ls₂.toCommutatorFree := by
  have hlt₁ : ∀ (m i : Fin s), Fin.castAdd t m < Fin.castAdd t i ↔ m < i :=
    fun _ _ => Iff.rfl
  have hlt₂ : ∀ (m : Fin t) (i : Fin s), ¬ Fin.natAdd s m < Fin.castAdd t i := by
    intro m i; rw [Fin.lt_def]; simp; omega
  have hlt₃ : ∀ (m : Fin s) (j : Fin t), Fin.castAdd t m < Fin.natAdd s j := by
    intro m j; rw [Fin.lt_def]; simp; omega
  have hlt₄ : ∀ (m j : Fin t), Fin.natAdd s m < Fin.natAdd s j ↔ m < j :=
    fun _ _ => Fin.natAdd_lt_natAdd_iff s
  refine CommutatorFreeMethod.ext' (funext fun i => ?_) ?_
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [CommutatorFreeMethod.compose_stageExps_castAdd, toCommutatorFree_stageExps,
        toCommutatorFree_stageExps, finRange_add]
      simp [List.filter_append, List.filter_map, Function.comp_def, hlt₁, hlt₂,
        beta_append_castAdd, List.map_map]
    · rw [CommutatorFreeMethod.compose_stageExps_natAdd, toCommutatorFree_stageExps,
        toCommutatorFree_stageExps, toCommutatorFree_stepExps, finRange_add]
      simp [List.filter_append, List.filter_map, Function.comp_def, hlt₃, hlt₄,
        beta_append_castAdd, beta_append_natAdd, List.map_map]
  · rw [toCommutatorFree_stepExps, CommutatorFreeMethod.compose, toCommutatorFree_stepExps,
      toCommutatorFree_stepExps, finRange_add]
    simp [Function.comp_def, beta_append_castAdd, beta_append_natAdd, List.map_map]

/-! ### Flat collapse -/

/-- Negate the weights `B`: the scheme with step `-h`. -/
def neg (ls : LowStorage s R) : LowStorage s R := ⟨ls.A, -ls.B⟩

theorem beta_neg (ls : LowStorage s R) (m j : Fin s) : (neg ls).beta m j = -ls.beta m j := by
  unfold beta
  split_ifs <;> simp [neg, prodA]

theorem toRK_neg (ls : LowStorage s R) : (neg ls).toRK = negScheme ls.toRK :=
  ext (fun i j => by simp [toRK_A, negScheme_A, beta_neg, Finset.sum_neg_distrib])
    fun j => by simp [toRK_b, negScheme_b, beta_neg]

/-- On a flat space a commutator-free method is the Runge–Kutta method that
sums its exponential coefficients. -/
def _root_.BSeries.CommutatorFreeMethod.flat {ι : Type*} (cf : CommutatorFreeMethod ι R) :
    RungeKutta ι R where
  A i j := ((cf.stageExps i).map (· j)).sum
  b j := (cf.stepExps.map (· j)).sum

theorem toRK_eq_flat (ls : LowStorage s R) : ls.toRK = ls.toCommutatorFree.flat :=
  ext (fun i j => by
      rw [toRK_A]
      change _ = ((ls.toCommutatorFree.stageExps i).map (· j)).sum
      rw [toCommutatorFree_stageExps, List.map_map]
      exact (sum_map_filter_finRange i fun m => ls.beta m j).symm)
    fun j => by simp [toRK_b, CommutatorFreeMethod.flat, toCommutatorFree_stepExps,
      Fin.sum_univ_def, Function.comp_def]

omit [Field R] in
theorem _root_.BSeries.CommutatorFreeMethod.flat_compose [Field R]
    (cf₁ : CommutatorFreeMethod (Fin s) R) (cf₂ : CommutatorFreeMethod (Fin t) R) :
    (cf₁.compose cf₂).flat =
      (RungeKutta.compose cf₁.flat cf₂.flat).reindex finSumFinEquiv.symm := by
  refine ext (fun i j => ?_) fun j => ?_
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [CommutatorFreeMethod.flat, reindex, CommutatorFreeMethod.inlComb,
        CommutatorFreeMethod.inrComb, Function.comp_def]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
      simp [CommutatorFreeMethod.flat, reindex, CommutatorFreeMethod.compose,
        CommutatorFreeMethod.inlComb, CommutatorFreeMethod.inrComb, Function.comp_def]

theorem weight_toRK_append (ls₁ : LowStorage s R) (ls₂ : LowStorage t R) (τ : PTree) :
    weight (ls₁.append ls₂).toRK τ = weight (RungeKutta.compose ls₁.toRK ls₂.toRK) τ := by
  rw [toRK_eq_flat, toCommutatorFree_append, CommutatorFreeMethod.flat_compose, weight_reindex,
    ← toRK_eq_flat, ← toRK_eq_flat]

end RungeKutta.LowStorage

namespace WilliamsonMoments

/-- A homogeneous polynomial of degree `n` picks up `(-1)ⁿ` when every
moment `M_σ` is replaced by `(-1)^|σ| M_σ`. -/
theorem Poly.Homogeneous.eval_neg_one_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    {p : Poly} {n : ℕ} (hp : p.Homogeneous n) (X : PTree → R) :
    p.eval (fun t => (-1) ^ PTree.order t * X t) = (-1) ^ n * p.eval X := by
  induction hp with
  | zero => simp
  | monomial ts =>
      simp only [Poly.eval]
      induction ts with
      | nil => simp
      | cons t ts ih => simp_all [PTree.orderList_cons, pow_add]; ring
  | add _ _ hp hq => simp only [map_add, hp, hq, mul_add]
  | scale c _ hp => simp only [map_smul, hp, mul_smul_comm]

variable {s : ℕ} {K : Type*} [Field K] [CharZero K]

/-- The `h ↦ -h` lift has the grading-signed Lie–Butcher series. -/
theorem series_neg (ls : RungeKutta.LowStorage s K) (ω : PlanarForest) :
    ls.neg.toCommutatorFree.series ω =
      (-1) ^ PTree.orderList ω * ls.toCommutatorFree.series ω := by
  rw [toCommutatorFree_series, toCommutatorFree_series, RungeKutta.LowStorage.toRK_neg,
    funext (RungeKutta.weight_negScheme ls.toRK)]
  exact (homogeneous_orderedForest ω).eval_neg_one_pow _

/-- Owren's recursion `flowChar` computes the moment polynomials. -/
theorem flowChar_eq_polyFlow (ls : RungeKutta.LowStorage s K) :
    ∀ n e (ω : PlanarForest), PTree.orderList ω ≤ n → e ≤ s →
      RungeKutta.LowStorage.flowChar ls e ω = polyFlow ls e ω := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro e
  induction e with
  | zero => intro ω _ _; rw [RungeKutta.LowStorage.flowChar, polyFlow_zero]
  | succ e ihe =>
      intro ω hω he
      rw [RungeKutta.LowStorage.flowChar, polyFlow_succ ls e (by omega),
        RungeKutta.LowStorage.list_sum_range_eq]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ihe _ ((PTree.orderList_take_le ω j).trans hω) (by omega), mul_assoc,
        List.attach_map_val (f := fun τ => ((List.range s).map fun i =>
          (if h : e < s ∧ i < s then ls.beta ⟨e, h.1⟩ ⟨i, h.2⟩ else 0) *
            RungeKutta.LowStorage.flowChar ls i (PTree.children τ)).sum)]
      congr 2
      refine congrArg List.prod (List.map_congr_left fun τ hτ => ?_)
      have hord : PTree.orderList τ.children < n := by
        have h1 := PTree.order_le_orderList_of_mem hτ
        have h2 := PTree.orderList_drop_le ω j
        have h3 := PTree.order_eq_one_add_orderList_children τ
        omega
      rw [RungeKutta.LowStorage.list_sum_range_eq, ← RungeKutta.LowStorage.sum_range_dite_eq_sum_univ]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi : i < s := Finset.mem_range.1 hi
      rw [dite_eq_left ⟨by omega, hi⟩, dite_eq_left hi,
        ihn _ hord i τ.children le_rfl hi.le]

/-- The two definitions of the lift's Lie–Butcher character agree. -/
theorem methodChar_eq_series (ls : RungeKutta.LowStorage s K) :
    RungeKutta.LowStorage.methodChar ls = ls.toCommutatorFree.series := funext fun ω => by
  rw [RungeKutta.LowStorage.methodChar, flowChar_eq_polyFlow ls _ s ω le_rfl le_rfl,
    toCommutatorFree_series, polyFlow, funext (momentPrefix_eq_weight ls)]

end WilliamsonMoments

namespace RungeKutta

/-- A tableau of antisymmetric order `m` composed with its `h ↦ -h` copy is
the identity through order `m`. -/
theorem weight_compose_negScheme_eq_zero {ι : Type*} [Fintype ι] {R : Type*} [Field R]
    [CharZero R] [Invertible (2 : R)] (rk : RungeKutta ι R) {m : ℕ}
    (h : ForestAlgebra.Character.HasAntisymOrder (Series.toCharacter (series rk)) m)
    (τ : PTree) (hτ : PTree.order τ ≤ m) :
    weight (compose (negScheme rk) rk) τ = 0 := by
  have hswap : compose (negScheme rk) rk = negScheme (compose rk (negScheme rk)) :=
    ext (by rintro (i | i) (j | j) <;> simp) (by rintro (j | j) <;> simp)
  have hc := ForestAlgebra.Character.convolution_involution_evalForest_of_hasAntisymOrder h
    (RootedForest.singleton (RootedTree.ofPTree τ))
    (by rw [RootedForest.order_singleton, RootedTree.order_ofPTree]; exact hτ)
  rw [← toCharacter_series_negScheme, ← toCharacter_series_compose,
    toCharacter_series_evalForest, forestWeight_singleton, treeWeight_ofPTree,
    HopfAlgebras.ForestAlgebra.Character.unit_evalForest] at hc
  rw [hswap, weight_negScheme, hc]
  simp [ForestAlgebra.counitCoeff, RootedForest.singleton_ne_zero]

end RungeKutta

/-- **Antisymmetric order transfer.** If a Williamson 2N scheme has
classical antisymmetric order `m`, its commutator-free lift has planar
antisymmetric order `m` (arXiv:2509.20599, Theorem E.1(2)). -/
theorem williamson_antisym_order_transfer {s : ℕ} {K : Type*} [Field K] [CharZero K]
    [Invertible (2 : K)] (ls : RungeKutta.LowStorage s K) {m : ℕ}
    (h : ForestAlgebra.Character.HasAntisymOrder (Series.toCharacter (RungeKutta.series ls.toRK)) m) :
    LSSeries.HasPlanarAntisymOrder (RungeKutta.LowStorage.methodChar ls) m := by
  intro τ hτ
  have hsigned : (fun ω => (-1 : K) ^ PTree.orderList ω * RungeKutta.LowStorage.methodChar ls ω) =
      ls.neg.toCommutatorFree.series :=
    funext fun ω => by rw [WilliamsonMoments.series_neg, WilliamsonMoments.methodChar_eq_series]
  rw [LSSeries.symmetricDefect, hsigned, WilliamsonMoments.methodChar_eq_series,
    ← CommutatorFreeMethod.series_compose, ← RungeKutta.LowStorage.toCommutatorFree_append,
    WilliamsonMoments.toCommutatorFree_series]
  have hn : PTree.orderList [τ] = PTree.order τ := by simp [PTree.orderList_cons]
  rw [(WilliamsonMoments.homogeneous_orderedForest [τ]).eval_congr _ (fun _ => 0) fun t ht => by
    rw [RungeKutta.LowStorage.weight_toRK_append, RungeKutta.LowStorage.toRK_neg]
    exact RungeKutta.weight_compose_negScheme_eq_zero _ h t (ht.trans (hn ▸ hτ))]
  exact (WilliamsonMoments.homogeneous_orderedForest [τ]).eval_zero (hn ▸ PTree.order_pos τ)

end BSeries
