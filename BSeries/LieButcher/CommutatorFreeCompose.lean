import BSeries.LieButcher.CommutatorFreeSeries

/-!
# Composition of commutator-free methods

Running one commutator-free method after another convolves their
Lie–Butcher series with the Munthe-Kaas–Wright coproduct:

  `(cf₁.compose cf₂).series = mkwConvolution cf₁.series cf₂.series`.

The proof uses only that `expCoeff` is multilinear in its letters, that
`cf₁.series` is a shuffle character, Chen's identity, and the recursion
`mkwTerms_concat` of the MKW coproduct.
-/

namespace BSeries

open HopfAlgebras RoughPaths

namespace CommutatorFreeMethod

variable {κ : Type*} {R : Type*} [Field R]

/-! ### Multilinear word functionals -/

/-- A functional on words of vectors that is linear in every letter. -/
def IsMultilinear (E : List (κ → R) → R) : Prop :=
  ∀ (u v : List (κ → R)) (c : R) (x y : κ → R),
    E (u ++ (c • x + y) :: v) = c * E (u ++ x :: v) + E (u ++ y :: v)

namespace IsMultilinear

variable {E : List (κ → R) → R}

theorem zero (hE : IsMultilinear E) (u v : List (κ → R)) : E (u ++ 0 :: v) = 0 := by
  have h := hE u v 1 0 0
  rw [one_smul, add_zero, one_mul] at h
  linear_combination -h

/-- Linearity in one letter for a finite linear combination. -/
theorem sum {ι' : Type*} (hE : IsMultilinear E) (u v : List (κ → R)) (c : ι' → R)
    (x : ι' → κ → R) :
    ∀ l : List ι', E (u ++ (l.map fun q => c q • x q).sum :: v) =
      (l.map fun q => c q * E (u ++ x q :: v)).sum
  | [] => by simpa using hE.zero u v
  | q :: l => by rw [List.map_cons, List.sum_cons, hE, sum hE u v c x l]; simp

/-- Fixing a final letter keeps a functional multilinear. -/
theorem append (hE : IsMultilinear E) (z : List (κ → R)) :
    IsMultilinear fun w => E (w ++ z) := by
  intro u v c x y
  simpa only [List.append_assoc, List.cons_append] using hE u (v ++ z) c x y

end IsMultilinear

private theorem splits_append_cons {α : Type*} (z : α) (v : List α) :
    ∀ u : List α, Word.splits (u ++ z :: v) =
      (Word.splits u).map (fun p => (p.1, p.2 ++ z :: v)) ++
        (Word.splits v).map fun p => (u ++ z :: p.1, p.2)
  | [] => by simp
  | x :: u => by
      rw [List.cons_append, Word.splits_cons, splits_append_cons z v u, Word.splits_cons]
      simp [Function.comp_def]

/-- Concatenation (Chen) products of multilinear functionals are multilinear. -/
theorem IsMultilinear.tensorProduct {E₁ E₂ : List (κ → R) → R}
    (h₁ : IsMultilinear E₁) (h₂ : IsMultilinear E₂) :
    IsMultilinear (Word.tensorProduct E₁ E₂) := by
  intro u v c x y
  simp only [Word.tensorProduct, Word.coeff, splits_append_cons, List.map_append,
    List.map_map, List.sum_append, Function.comp_def, h₂ _ v, h₁ u, mul_add, add_mul,
    List.sum_map_add, ← List.sum_map_mul_left]
  simp only [mul_left_comm (E₁ _) c, mul_assoc]
  ring

omit [Field R] in
private theorem isMultilinear_linearSignature [Field R] {v : (κ → R) → R}
    (hv : ∀ (c : R) (x y : κ → R), v (c • x + y) = c * v x + v y) :
    IsMultilinear (Word.linearSignature v) := by
  intro u w c x y
  simp only [Word.linearSignature, List.map_append, List.map_cons, List.prod_append,
    List.prod_cons, List.length_append, List.length_cons, hv]
  ring

/-- The signature of a path with linear segments is multilinear. -/
theorem isMultilinear_piecewiseLinearSignature (segs : List ((κ → R) → R))
    (hsegs : ∀ v ∈ segs, ∀ (c : R) (x y : κ → R), v (c • x + y) = c * v x + v y) :
    IsMultilinear (Word.piecewiseLinearSignature segs) := by
  induction segs using List.reverseRecOn with
  | nil =>
      intro u v c x y
      rcases u with _ | ⟨a, u⟩ <;> simp [Word.unit]
  | append_singleton segs v ih =>
      rw [Word.piecewiseLinearSignature_append, Word.piecewiseLinearSignature_singleton]
      exact (ih fun w hw => hsegs w (by simp [hw])).tensorProduct
        (isMultilinear_linearSignature (hsegs v (by simp)))

variable [Fintype κ]

/-- `expCoeff` is multilinear in the stage vectors. -/
theorem isMultilinear_expCoeff (cs : List (StageCombination κ R)) :
    IsMultilinear (expCoeff cs) := by
  refine isMultilinear_piecewiseLinearSignature _ fun v hv c x y => ?_
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hv
  simp only [StageCombination.eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The cut lemma -/

private theorem list_sum_comm {A B : Type*} (l₁ : List A) (l₂ : List B) (f : A → B → R) :
    (l₁.map fun a => (l₂.map fun b => f a b).sum).sum =
      (l₂.map fun b => (l₁.map fun a => f a b).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]

omit [Fintype κ] in
/-- **Cut lemma.** If each tree's slope `s t` is the MKW expansion of the
slopes `σ` of its children, weighted by a shuffle character `α`, then
splitting a forest between `α` and a multilinear functional `E` of the
slopes `s` is the MKW convolution of `α` with `E` of the slopes `σ`. -/
theorem sum_splits_eq_mkwTerms (α : PlanarForest → R)
    (hα : PlanarForest.IsShuffleCharacter α) (σ s : PTree → κ → R) :
    ∀ (ω : PlanarForest) (E : List (κ → R) → R), IsMultilinear E →
      (∀ t ∈ ω, s t = ((PlanarForest.mkwTerms t.children).map fun q =>
        α q.1 • σ (.node q.2)).sum) →
      ((Word.splits ω).map fun p => α p.1 * E (p.2.map s)).sum =
        ((PlanarForest.mkwTerms ω).map fun q => α q.1 * E (q.2.map σ)).sum := by
  intro ω
  induction ω using List.reverseRecOn with
  | nil => intro E _ _; simp
  | append_singleton ω t ih =>
      intro E hE hs
      have hst := hs t (by simp)
      have ih' : ∀ q : PlanarForest × PlanarForest,
          ((Word.splits ω).map fun p => α p.1 * E (p.2.map s ++ [σ (.node q.2)])).sum =
            ((PlanarForest.mkwTerms ω).map fun r =>
              α r.1 * E (r.2.map σ ++ [σ (.node q.2)])).sum :=
        fun q => ih _ (hE.append _) fun t' ht' => hs t' (by simp [ht'])
      have hsplit : Word.splits (ω ++ [t]) =
          (Word.splits ω).map (fun p => (p.1, p.2 ++ [t])) ++ [(ω ++ [t], [])] := by
        simpa using splits_append_cons t [] ω
      rw [hsplit, PlanarForest.mkwTerms_concat]
      simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons,
        List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero,
        hst, hE.sum _ [] _ _, List.flatMap, List.map_flatten, List.sum_flatten,
        ← List.sum_map_mul_left]
      rw [add_comm]
      congr 1
      conv_lhs => rw [list_sum_comm]
      conv_rhs => rw [list_sum_comm]
      refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
      have h1 : ∀ r : PlanarForest × PlanarForest,
          ((Word.shuffle r.1 q.1).map fun x => α x * E (r.2.map σ ++ [σ (.node q.2)])).sum =
            α q.1 * (α r.1 * E (r.2.map σ ++ [σ (.node q.2)])) := fun r => by
        rw [List.sum_map_mul_right, hα.2]; ring
      simp only [h1, mul_left_comm (α _) (α q.1), List.sum_map_mul_left, ih' q]


/-! ### Composition -/

omit [Fintype κ] in
private theorem piecewiseLinearSignature_map_comp {α β : Type*} (f : α → β)
    (segs : List (β → R)) :
    Word.piecewiseLinearSignature (segs.map (· ∘ f)) =
      Word.comapMapLetters f (Word.piecewiseLinearSignature segs) := by
  induction segs using List.reverseRecOn with
  | nil => exact (Word.comapMapLetters_unit f).symm
  | append_singleton segs v ih =>
      rw [List.map_append, Word.piecewiseLinearSignature_append,
        Word.piecewiseLinearSignature_append, ih, List.map_singleton,
        Word.piecewiseLinearSignature_singleton, Word.piecewiseLinearSignature_singleton,
        ← Word.tensorProduct_comapMapLetters]
      congr 1
      funext w
      simp [Word.linearSignature, Word.comapMapLetters, List.map_map, Function.comp_def]

/-- Chen's identity for concatenated exponential lists. -/
theorem expCoeff_append (cs ds : List (StageCombination κ R)) (w : List (κ → R)) :
    expCoeff (cs ++ ds) w =
      ((Word.splits w).map fun p => expCoeff cs p.1 * expCoeff ds p.2).sum := by
  rw [expCoeff, List.map_append, Word.piecewiseLinearSignature_append]; rfl

variable {s t : ℕ}

/-- Extend a combination of the first method's stages by zero. -/
def inlComb (c : StageCombination (Fin s) R) : StageCombination (Fin (s + t)) R :=
  Fin.append c 0

/-- Extend a combination of the second method's stages by zero. -/
def inrComb (c : StageCombination (Fin t) R) : StageCombination (Fin (s + t)) R :=
  Fin.append 0 c

theorem expCoeff_map_inl (cs : List (StageCombination (Fin s) R))
    (w : List (Fin (s + t) → R)) :
    expCoeff (cs.map (inlComb (t := t))) w = expCoeff cs (w.map (· ∘ Fin.castAdd t)) := by
  have h : (cs.map (inlComb (t := t))).map
        (fun c (k : Fin (s + t) → R) => StageCombination.eval c k) =
      (cs.map fun c (k : Fin s → R) => StageCombination.eval c k).map
        (· ∘ (· ∘ Fin.castAdd t)) := by
    simp [List.map_map, Function.comp_def, inlComb, StageCombination.eval, Fin.sum_univ_add]
  rw [expCoeff, h, piecewiseLinearSignature_map_comp]; rfl

theorem expCoeff_map_inr (cs : List (StageCombination (Fin t) R))
    (w : List (Fin (s + t) → R)) :
    expCoeff (cs.map (inrComb (s := s))) w = expCoeff cs (w.map (· ∘ Fin.natAdd s)) := by
  have h : (cs.map (inrComb (s := s))).map
        (fun c (k : Fin (s + t) → R) => StageCombination.eval c k) =
      (cs.map fun c (k : Fin t → R) => StageCombination.eval c k).map
        (· ∘ (· ∘ Fin.natAdd s)) := by
    simp [List.map_map, Function.comp_def, inrComb, StageCombination.eval, Fin.sum_univ_add]
  rw [expCoeff, h, piecewiseLinearSignature_map_comp]; rfl

/-- One step of `cf₁` followed by one step of `cf₂`. -/
def compose (cf₁ : CommutatorFreeMethod (Fin s) R) (cf₂ : CommutatorFreeMethod (Fin t) R) :
    CommutatorFreeMethod (Fin (s + t)) R where
  stageExps := Fin.append (fun i => (cf₁.stageExps i).map inlComb)
    fun j => cf₁.stepExps.map inlComb ++ (cf₂.stageExps j).map inrComb
  stepExps := cf₁.stepExps.map inlComb ++ cf₂.stepExps.map inrComb

variable (cf₁ : CommutatorFreeMethod (Fin s) R) (cf₂ : CommutatorFreeMethod (Fin t) R)

@[simp] theorem compose_stageExps_castAdd (i : Fin s) :
    (cf₁.compose cf₂).stageExps (Fin.castAdd t i) = (cf₁.stageExps i).map inlComb := by
  simp [compose]

@[simp] theorem compose_stageExps_natAdd (j : Fin t) :
    (cf₁.compose cf₂).stageExps (Fin.natAdd s j) =
      cf₁.stepExps.map inlComb ++ (cf₂.stageExps j).map inrComb := by
  simp [compose]

/-- The first method's stages do not see the second method. -/
theorem slope_compose_inl :
    ∀ τ : PTree, (fun i => (cf₁.compose cf₂).slope τ (Fin.castAdd t i)) = cf₁.slope τ
  | .node ts => by
      funext i
      rw [slope_node, slope_node]
      rw [compose_stageExps_castAdd, expCoeff_map_inl, List.map_map]
      exact congrArg _ (List.map_congr_left fun u hu => slope_compose_inl u)
  termination_by τ => PTree.order τ
  decreasing_by exact PTree.order_lt_of_mem_children hu

theorem isShuffleCharacter_series [CharZero R] {ι : Type*} [Fintype ι]
    (cf : CommutatorFreeMethod ι R) : PlanarForest.IsShuffleCharacter cf.series := by
  have h := (Word.isGroupLike_piecewiseLinearSignature
    (cf.stepExps.map fun c k => StageCombination.eval c k)).comapMapLetters cf.slope
  exact ⟨h.1, fun ω₁ ω₂ => (h.2 ω₁ ω₂).symm⟩

/-- Composing exponential lists after `cf₁`: the splits of a forest between
`cf₁` and `cs` are the MKW convolution of `cf₁.series` with `cs` on the
second method's slopes. -/
private theorem expCoeff_compose_append [CharZero R] (cs : List (StageCombination (Fin t) R))
    (ts : List PTree)
    (hs : ∀ τ ∈ ts, (fun j => (cf₁.compose cf₂).slope τ (Fin.natAdd s j)) =
      ((PlanarForest.mkwTerms τ.children).map fun q =>
        cf₁.series q.1 • cf₂.slope (.node q.2)).sum) :
    expCoeff (cf₁.stepExps.map inlComb ++ cs.map inrComb)
        (ts.map (cf₁.compose cf₂).slope) =
      ((PlanarForest.mkwTerms ts).map fun q =>
        cf₁.series q.1 * expCoeff cs (q.2.map cf₂.slope)).sum := by
  rw [expCoeff_append, ← Word.splits_map, List.map_map]
  simp only [Function.comp_def, expCoeff_map_inl, expCoeff_map_inr, List.map_map]
  have h1 : ∀ p : List PTree, expCoeff cf₁.stepExps
      (p.map fun x => fun i => (cf₁.compose cf₂).slope x (Fin.castAdd t i)) = cf₁.series p := by
    intro p
    rw [List.map_congr_left fun x _ => slope_compose_inl cf₁ cf₂ x]; rfl
  simp only [h1]
  exact sum_splits_eq_mkwTerms _ (isShuffleCharacter_series cf₁) cf₂.slope
    (fun τ j => (cf₁.compose cf₂).slope τ (Fin.natAdd s j)) ts _ (isMultilinear_expCoeff cs) hs

/-- The second method's stages see the whole first step, by MKW cuts. -/
theorem slope_compose_inr [CharZero R] :
    ∀ τ : PTree, (fun j => (cf₁.compose cf₂).slope τ (Fin.natAdd s j)) =
      ((PlanarForest.mkwTerms τ.children).map fun q =>
        cf₁.series q.1 • cf₂.slope (.node q.2)).sum
  | .node ts => by
      funext j
      rw [slope_node]
      rw [compose_stageExps_natAdd, expCoeff_compose_append cf₁ cf₂ _ ts fun u hu => slope_compose_inr u,
        Pi.list_sum_apply, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
      simp [slope_node]
  termination_by τ => PTree.order τ
  decreasing_by exact PTree.order_lt_of_mem_children hu

/-- **Composition of commutator-free methods** is the MKW (Grossman–Larson)
convolution of their Lie–Butcher series (Munthe-Kaas–Wright,
arXiv:math/0603023, Section 3). -/
theorem series_compose [CharZero R] :
    (cf₁.compose cf₂).series = PlanarForest.mkwConvolution cf₁.series cf₂.series := by
  funext ω
  exact expCoeff_compose_append cf₁ cf₂ cf₂.stepExps ω
    fun u _ => slope_compose_inr cf₁ cf₂ u

end CommutatorFreeMethod

end BSeries
