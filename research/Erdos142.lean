import FormalConjecturesForMathlib.Combinatorics.AP.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.Bertrand

/-!
# Cyclic transference and disjoint progressions for Erdős problem 142

Theorems use the pinned upstream definition of the extremal function. The main
transfer is valid for each nonnegative real exponent, and the packing theorem
describes a special case for the unresolved comparison of lengths four and three.

Checked with Lean 4.33.1 and google-deepmind/formal-conjectures at
9097e2f90e66d2f6244209cb1c07f7120d17ec53. Build
FormalConjecturesForMathlib.Combinatorics.AP.Basic and run lake env lean on this file.
The main results are event_iff_prime, NineTile.card, and bound_by_tiled_sets.
-/

namespace Erdos142Transfer

abbrev Colouring := Nat → Bool
abbrev TripleRelation := Nat → Nat → Nat → Prop

def IntervalTriple (x y z : Nat) : Prop := x + z = y + y

def CyclicTriple (m x y z : Nat) : Prop := (x + z) % m = (y + y) % m

/-- An ordered progression of k distinct terms, written in least nonnegative representatives.
The consecutive midpoint equations allow either orientation. -/
def HasAP (k n : Nat) (rel : TripleRelation) (A : Colouring) : Prop :=
  ∃ u : Nat → Nat,
    (∀ i, i < k → u i < n ∧ A (u i) = true) ∧
    (∀ i j, i < k → j < k → u i = u j → i = j) ∧
    ∀ i, i + 2 < k → rel (u i) (u (i+1)) (u (i+2))

def count (A : Colouring) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => count A start n + (if A (start+n) then 1 else 0)

theorem count_le (A : Colouring) (start n : Nat) : count A start n ≤ n := by
  induction n with
  | zero => simp [count]
  | succ n ih => simp only [count]; split <;> omega

theorem count_congr {A B : Colouring} {start n : Nat}
    (h : ∀ x, start ≤ x → x < start+n → A x = B x) :
    count A start n = count B start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    rw [ih (fun x hx hx' => h x hx (by omega)), h (start+n) (by omega) (by omega)]

theorem count_split (A : Colouring) (start n t : Nat) :
    count A start (n+t) = count A start n + count A (start+n) t := by
  induction t with
  | zero => simp [count]
  | succ t ih =>
    change count A start (n+t) + _ = count A start n + (count A (start+n) t + _)
    rw [ih]
    simp [Nat.add_assoc]

theorem count_shift (A : Colouring) (lo n : Nat) :
    count (fun x => A (lo+x)) 0 n = count A lo n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [count, ih]

def Attained (k n : Nat) (rel : TripleRelation) (v : Nat) : Prop :=
  ∃ A : Colouring, ¬ HasAP k n rel A ∧ count A 0 n = v

/-- Largest feasible natural number up to a bound. -/
noncomputable def best (P : Nat → Prop) : Nat → Nat := by
  classical
  exact fun
    | 0 => 0
    | n+1 => if P (n+1) then n+1 else best P n

theorem best_spec {P : Nat → Prop} (h : P 0) (n : Nat) : P (best P n) := by
  induction n with
  | zero => simpa [best] using h
  | succ n ih => rw [best]; split <;> assumption

theorem le_best {P : Nat → Prop} {v n : Nat} (hv : P v) (hle : v ≤ n) :
    v ≤ best P n := by
  induction n with
  | zero => simpa [best] using hle
  | succ n ih =>
    rw [best]
    split
    · exact hle
    · rename_i hn
      have hne : v ≠ n+1 := fun e => hn (e ▸ hv)
      exact ih (by omega)

noncomputable def extremal (k n : Nat) (rel : TripleRelation) := best (Attained k n rel) n
noncomputable def interval (k n : Nat) := extremal k n IntervalTriple
noncomputable def cyclic (k m : Nat) := extremal k m (CyclicTriple m)

theorem attained_extremal {k : Nat} (hk : 0 < k) (n : Nat) (rel : TripleRelation) :
    Attained k n rel (extremal k n rel) := by
  apply best_spec
  refine ⟨fun _ => false, ?_, ?_⟩
  · rintro ⟨u, hu, -⟩
    exact Bool.noConfusion (hu 0 hk).2
  · induction n with
    | zero => rfl
    | succ n ih => simpa [count] using ih

theorem bound_of_free {k n : Nat} {rel : TripleRelation} {A : Colouring}
    (hf : ¬ HasAP k n rel A) : count A 0 n ≤ extremal k n rel :=
  le_best ⟨A, hf, rfl⟩ (count_le A 0 n)

lemma count_mono_length (A : Colouring) (s : ℕ) {n m : ℕ} (h : n ≤ m) :
    count A s n ≤ count A s m := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [count_split]
  omega

theorem interval_le_cyclic_of_width {k n m : ℕ} (hk : 0 < k) (hw : 2*n ≤ m) :
    interval k n ≤ cyclic k m := by
  obtain ⟨A, hf, hv⟩ := attained_extremal hk n IntervalTriple
  let B : Colouring := fun x => if x < n then A x else false
  have hB : ¬ HasAP k m (CyclicTriple m) B := by
    rintro ⟨u, hu, hd, hm⟩
    have hsmall (i : ℕ) (hi : i < k) : u i < n ∧ A (u i) = true := by
      have ha := (hu i hi).2
      by_cases h : u i < n
      · exact ⟨h, by simpa [B, h] using ha⟩
      · simp [B, h] at ha
    apply hf
    refine ⟨u, hsmall, hd, ?_⟩
    intro i hi
    have h0 := (hsmall i (by omega)).1
    have h1 := (hsmall (i+1) (by omega)).1
    have h2 := (hsmall (i+2) hi).1
    simpa only [CyclicTriple, Nat.mod_eq_of_lt (show u i + u (i+2) < m by omega),
      Nat.mod_eq_of_lt (show u (i+1) + u (i+1) < m by omega), IntervalTriple] using hm i hi
  have eqn : count B 0 n = count A 0 n :=
    count_congr (by intro x _ hx; simp [B, show x < n by omega])
  change extremal k n IntervalTriple ≤ _
  rw [← hv, ← eqn]
  exact (count_mono_length B 0 (show n ≤ m by omega)).trans (bound_of_free hB)

theorem cyclic_le_blocks {k n m q : ℕ} (hk : 0 < k) (hw : m ≤ q*n) :
    cyclic k m ≤ q * interval k n := by
  obtain ⟨A, hf, hv⟩ := attained_extremal hk m (CyclicTriple m)
  let B : Colouring := fun x => if x < m then A x else false
  have he : count B 0 m = count A 0 m := count_congr (by
    intro x _ hx; simp [B, show x < m by omega])
  have hblock (lo : ℕ) : count B lo n ≤ interval k n := by
    rw [← count_shift]
    apply bound_of_free
    rintro ⟨u, hu, hd, hm⟩
    apply hf
    refine ⟨fun i => lo + u i, ?_, ?_, ?_⟩
    · intro i hi
      have h := (hu i hi).2
      by_cases h' : lo + u i < m
      · exact ⟨h', by simpa [B, h'] using h⟩
      · simp [B, h'] at h
    · intro i j hi hj he'
      exact hd i j hi hj (Nat.add_left_cancel he')
    · intro i hi
      have hh := hm i hi
      change u i + u (i+2) = u (i+1) + u (i+1) at hh
      apply congrArg (fun x : ℕ => x % m)
      change (lo + u i) + (lo + u (i+2)) = (lo + u (i+1)) + (lo + u (i+1))
      omega
  have hlen (j : ℕ) : count B 0 (j*n) ≤ j * interval k n := by
    induction j with
    | zero => simp [count]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.succ_mul, count_split, Nat.zero_add]
      exact Nat.add_le_add ih (hblock _)
  change extremal k m (CyclicTriple m) ≤ _
  rw [← hv, ← he]
  exact (count_mono_length B 0 hw).trans (hlen q)

theorem interval_le_cyclic {k n : ℕ} (hk : 0 < k) : interval k n ≤ cyclic k (2*n) :=
  interval_le_cyclic_of_width hk (Nat.le_refl _)

theorem cyclic_le_twice_interval {k n : ℕ} (hk : 0 < k) :
    cyclic k (2*n) ≤ 2 * interval k n := cyclic_le_blocks hk (Nat.le_refl _)

/-- Midpoint equations for ordered natural representatives give an ordinary integer AP. -/
theorem interval_affine {k : Nat} (u : Nat → Nat)
    (hm : ∀ i, i+2 < k → IntervalTriple (u i) (u (i+1)) (u (i+2))) :
    ∀ i, i < k → (u i : Int) = (u 0 : Int) + (i : Int) * ((u 1 : Int) - u 0) := by
  let d : Int := (u 1 : Int) - u 0
  have hstep (i : Nat) (hi : i+1 < k) : (u (i+1) : Int) = (u i : Int) + d := by
    induction i with
    | zero => dsimp [d]; omega
    | succ j ih =>
      have prev := ih (by omega)
      have h := hm j (by omega)
      change u j + u (j+2) = u (j+1) + u (j+1) at h
      change (u (j+2) : Int) = (u (j+1) : Int) + d
      omega
  intro i hi
  induction i with
  | zero => simp
  | succ j ih =>
    have hh := hstep j hi
    rw [hh, ih (by omega), Int.natCast_succ, Int.add_mul, Int.one_mul]
    omega

/-- One fixed-exponent version of the team's integer moment estimate. -/
def EventuallyBound (f g size : Nat → Nat) (a b c : Nat) : Prop :=
  ∃ K start : Nat, ∀ n, start ≤ n → (f n)^a ≤ K * (size n)^b * (g n)^c

/-- Transfer at the same physical scale, with the appropriate group order in the bound.
For the event criterion use a=2m, b=m-1, c=m+1. -/
theorem eventual_moments_iff (a b c : Nat) :
    EventuallyBound (interval 4) (interval 3) id a b c ↔
    EventuallyBound (fun n => cyclic 4 (2*n)) (fun n => cyclic 3 (2*n))
      (fun n => 2*n) a b c := by
  constructor
  · rintro ⟨K, start, h⟩
    refine ⟨2^a * K, start, ?_⟩
    intro n hn
    have hi := h n hn
    change interval 4 n ^ a ≤ K * n^b * interval 3 n ^ c at hi
    calc
      cyclic 4 (2*n) ^ a ≤ (2 * interval 4 n)^a :=
        Nat.pow_le_pow_left (cyclic_le_twice_interval (by decide)) _
      _ = 2^a * interval 4 n ^ a := Nat.mul_pow _ _ _
      _ ≤ 2^a * (K * n^b * interval 3 n ^ c) := Nat.mul_le_mul_left _ hi
      _ = (2^a * K) * n^b * interval 3 n ^ c := by ac_rfl
      _ ≤ (2^a * K) * (2*n)^b * cyclic 3 (2*n)^c :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          (Nat.pow_le_pow_left (interval_le_cyclic (by decide)) _)
  · rintro ⟨K, start, h⟩
    refine ⟨K * 2^b * 2^c, start, ?_⟩
    intro n hn
    calc
      interval 4 n ^ a ≤ cyclic 4 (2*n)^a := Nat.pow_le_pow_left (interval_le_cyclic (by decide)) _
      _ ≤ K * (2*n)^b * cyclic 3 (2*n)^c := h n hn
      _ ≤ K * (2*n)^b * (2 * interval 3 n)^c :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cyclic_le_twice_interval (by decide)) _)
      _ = (K * 2^b * 2^c) * n^b * interval 3 n ^ c := by
        rw [Nat.mul_pow, Nat.mul_pow]; ac_rfl

end Erdos142Transfer

namespace Erdos142Transfer

-- Arithmetic-step characterization copied from the merged reduction by @mucoucah:
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos142.erdos_142.variants.lower.R3.lean
lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

/-- Selected positive integers corresponding to a Boolean mask starting at zero. -/
def selected (A : Colouring) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 => if A n then insert (n+1) (selected A n) else selected A n

lemma mem_selected {A : Colouring} {x n : ℕ} :
    x ∈ selected A n ↔ 0 < x ∧ x ≤ n ∧ A (x-1) = true := by
  induction n with
  | zero => simp [selected]; omega
  | succ n ih =>
    rw [selected]
    split <;> rename_i h
    · rw [Finset.mem_insert, ih]
      constructor
      · rintro (rfl | ⟨hx, hn, ha⟩)
        · exact ⟨by omega, le_rfl, by simpa using h⟩
        · exact ⟨hx, by omega, ha⟩
      · rintro ⟨hx, hn, ha⟩
        by_cases he : x = n+1
        · exact Or.inl he
        · exact Or.inr ⟨hx, by omega, ha⟩
    · rw [ih]
      constructor
      · rintro ⟨hx, hn, ha⟩; exact ⟨hx, by omega, ha⟩
      · rintro ⟨hx, hn, ha⟩
        have hne : x ≠ n+1 := by rintro rfl; simp_all
        exact ⟨hx, by omega, ha⟩

lemma selected_card (A : Colouring) (n : ℕ) : (selected A n).card = count A 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hout : n+1 ∉ selected A n := fun h => by have := (mem_selected.mp h).2.1; omega
    cases ha : A n <;> simp [selected, count, ih, ha, hout]

lemma selected_ap_iff {k n : ℕ} (hk : 1 < k) (A : Colouring) :
    (selected A n : Set ℕ).IsAPOfLengthFree k ↔ ¬ HasAP k n IntervalTriple A := by
  rw [apFree_iff hk]
  apply not_congr
  constructor
  · rintro ⟨a, d, hd, h⟩
    have ha := (mem_selected.mp (h 0 (by omega))).1
    simp only [Nat.zero_mul, Nat.add_zero] at ha
    refine ⟨fun i => a-1+i*d, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨_, hn, hx⟩ := mem_selected.mp (h i hi)
      change a-1+i*d < n ∧ A (a-1+i*d) = true
      exact ⟨by omega, by rwa [show a-1+i*d = a+i*d-1 by omega]⟩
    · intro i j _ _ he
      exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel he)
    · intro i _
      dsimp [IntervalTriple]
      simp only [Nat.add_mul, Nat.one_mul, Nat.two_mul]
      omega
  · rintro ⟨u, hu, hd, hm⟩
    have he : u 1 ≠ u 0 := fun e => by have := hd 1 0 hk (by omega) e; omega
    have hlin := interval_affine u hm
    have mem (i : ℕ) (hi : i < k) : u i+1 ∈ selected A n := by
      obtain ⟨hn, ha⟩ := hu i hi
      exact mem_selected.mpr ⟨by omega, by omega, by simpa using ha⟩
    by_cases hup : u 0 < u 1
    · refine ⟨u 0+1, u 1-u 0, by omega, ?_⟩
      intro i hi
      have hl := hlin i hi
      have hd' : ((u 1 - u 0 : ℕ) : ℤ) = (u 1 : ℤ) - u 0 := by omega
      have eqn : u 0+1+i*(u 1-u 0) = u i+1 := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [hd']
        omega
      rw [eqn]
      exact mem i hi
    · let j := k-1
      refine ⟨u j+1, u 0-u 1, by omega, ?_⟩
      intro i hi
      have hij : i ≤ j := by dsimp [j]; omega
      have hj : j < k := by dsimp [j]; omega
      have hl := hlin j hj
      have hr := hlin (j-i) (by omega)
      have hd' : ((u 0-u 1 : ℕ) : ℤ) = (u 0 : ℤ) - u 1 := by omega
      have eqn : u j+1+i*(u 0-u 1) = u (j-i)+1 := by
        apply Int.ofNat_inj.mp
        push_cast
        rw [hd']
        rw [Int.ofNat_sub hij, Int.sub_mul] at hr
        rw [show (u 0 : ℤ) - u 1 = -((u 1 : ℤ) - u 0) by omega, Int.mul_neg]
        omega
      rw [eqn]
      exact mem (j-i) (by omega)

theorem interval_eq_maxCard {k : ℕ} (hk : 1 < k) (n : ℕ) :
    interval k n = Set.IsAPOfLengthFree.maxCard k n := by
  classical
  apply le_antisymm
  · obtain ⟨A, hf, hv⟩ := attained_extremal (by omega : 0 < k) n IntervalTriple
    change extremal k n IntervalTriple ≤ _
    rw [← hv, ← selected_card]
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro _ ⟨S, hs, _, rfl⟩
      simpa using Finset.card_le_card hs
    · refine ⟨selected A n, ?_, (selected_ap_iff hk A).mpr hf, rfl⟩
      intro x hx
      have h := mem_selected.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, h.2.1⟩
  · apply csSup_le'
    rintro _ ⟨S, hs, hf, rfl⟩
    let A : Colouring := fun x => decide (x+1 ∈ S)
    have eqn : selected A n = S := by
      ext x
      rw [mem_selected]
      constructor
      · rintro ⟨hx, _, ha⟩
        simpa [A, show x-1+1 = x by omega] using ha
      · intro hx
        obtain ⟨hx1, hxn⟩ := Finset.mem_Icc.mp (hs hx)
        exact ⟨by omega, hxn, by simpa [A, show x-1+1 = x by omega] using hx⟩
    have hfree := (selected_ap_iff hk A).mp (eqn ▸ hf)
    rw [← eqn, selected_card]
    exact bound_of_free hfree

end Erdos142Transfer

namespace Erdos142Transfer

open Filter
open Set.IsAPOfLengthFree

noncomputable def intervalDensity (k n : ℕ) : ℝ := (maxCard k n : ℝ) / n
noncomputable def cyclicDensity (k n : ℕ) : ℝ := (cyclic k (2*n) : ℝ) / (2 * (n : ℝ))

lemma density_bounds {k n : ℕ} (hk : 1 < k) (hn : 0 < n) :
    cyclicDensity k n ≤ intervalDensity k n ∧ intervalDensity k n ≤ 2 * cyclicDensity k n := by
  have hr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hc := cyclic_le_twice_interval (n := n) (by omega : 0 < k)
  have hi := interval_le_cyclic (n := n) (by omega : 0 < k)
  rw [interval_eq_maxCard hk] at hc hi
  have hc' : (cyclic k (2*n) : ℝ) ≤ 2 * maxCard k n := by exact_mod_cast hc
  have hi' : (maxCard k n : ℝ) ≤ cyclic k (2*n) := by exact_mod_cast hi
  unfold cyclicDensity intervalDensity
  constructor <;> field_simp <;> nlinarith

lemma intervalDensity_nonneg (k n : ℕ) : 0 ≤ intervalDensity k n := by
  unfold intervalDensity
  positivity

lemma cyclicDensity_nonneg (k n : ℕ) : 0 ≤ cyclicDensity k n := by
  unfold cyclicDensity
  positivity

/-- The exact real-valued event hypothesis, transferred to cyclic groups of even order.
The same exponent works in each direction. -/
theorem relative_density_iff (θ : ℝ) (hθ : 0 ≤ θ) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (maxCard 4 n : ℝ) ≤ C * (n : ℝ) * ((maxCard 3 n : ℝ) / (n : ℝ)) ^ θ) ↔
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      cyclicDensity 4 n ≤ K * (cyclicDensity 3 n) ^ θ) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C * (2 : ℝ)^θ, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ), h] with n hn hb
    have hr : 0 < (n : ℝ) := by exact_mod_cast hn
    have hb' : intervalDensity 4 n ≤ C * (intervalDensity 3 n)^θ := by
      apply (div_le_iff₀ hr).mpr
      simpa only [intervalDensity, mul_right_comm] using hb
    calc
      cyclicDensity 4 n ≤ intervalDensity 4 n := (density_bounds (by decide) hn).1
      _ ≤ C * (intervalDensity 3 n)^θ := hb'
      _ ≤ C * (2 * cyclicDensity 3 n)^θ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (intervalDensity_nonneg _ _) (density_bounds (by decide) hn).2 hθ) hC.le
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (cyclicDensity_nonneg _ _)]; ring
  · rintro ⟨K, hK, h⟩
    refine ⟨2*K, by positivity, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ), h] with n hn hb
    have hr : 0 < (n : ℝ) := by exact_mod_cast hn
    have bound : intervalDensity 4 n ≤ (2*K) * (intervalDensity 3 n)^θ := calc
      intervalDensity 4 n ≤ 2 * cyclicDensity 4 n := (density_bounds (by decide) hn).2
      _ ≤ 2 * (K * cyclicDensity 3 n ^ θ) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = (2*K) * cyclicDensity 3 n ^ θ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (cyclicDensity_nonneg _ _)
        (density_bounds (by decide) hn).1 hθ) (by positivity)
    have hh := (div_le_iff₀ hr).mp bound
    simpa only [intervalDensity, mul_right_comm] using hh

theorem event_iff_cyclic :
    (∃ θ C : ℝ, 1/2 < θ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (maxCard 4 n : ℝ) ≤ C * (n : ℝ) * ((maxCard 3 n : ℝ) / (n : ℝ)) ^ θ) ↔
    (∃ θ K : ℝ, 1/2 < θ ∧ 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      cyclicDensity 4 n ≤ K * (cyclicDensity 3 n) ^ θ) := by
  constructor
  · rintro ⟨θ, C, ht, hc, h⟩
    obtain ⟨K, hK, hb⟩ := (relative_density_iff θ (by linarith)).mp ⟨C, hc, h⟩
    exact ⟨θ, K, ht, hK, hb⟩
  · rintro ⟨θ, K, ht, hK, h⟩
    obtain ⟨C, hc, hb⟩ := (relative_density_iff θ (by linarith)).mpr ⟨K, hK, h⟩
    exact ⟨θ, C, ht, hc, hb⟩

end Erdos142Transfer

namespace Erdos142Transfer

open Filter Set.IsAPOfLengthFree

noncomputable def groupDensity (k m : ℕ) : ℝ := (cyclic k m : ℝ) / m

lemma at_comparable_scale {k n m : ℕ} (hk : 1 < k) (hn : 0 < n)
    (hmin : 2*n ≤ m) (hmax : m ≤ 4*n) :
    groupDensity k m ≤ 4 * intervalDensity k n ∧
    intervalDensity k n ≤ 4 * groupDensity k m := by
  have h1 := interval_le_cyclic_of_width (k := k) (by omega) hmin
  have h2 := cyclic_le_blocks (k := k) (by omega) hmax
  rw [interval_eq_maxCard hk] at h1 h2
  have h1' : (maxCard k n : ℝ) ≤ cyclic k m := by exact_mod_cast h1
  have h2' : (cyclic k m : ℝ) ≤ 4 * maxCard k n := by exact_mod_cast h2
  have mn : (n : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
  have nm : (m : ℝ) ≤ 4*n := by exact_mod_cast hmax
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hq : (0 : ℝ) < m := hp.trans_le mn
  unfold intervalDensity groupDensity
  constructor <;> field_simp
  · nlinarith [mul_le_mul_of_nonneg_right h2' hp.le,
      mul_le_mul_of_nonneg_left mn (show 0 ≤ (maxCard k n : ℝ) by positivity)]
  · nlinarith [mul_le_mul_of_nonneg_right h1' hq.le,
      mul_le_mul_of_nonneg_left nm (show 0 ≤ (cyclic k m : ℝ) by positivity)]

/-- Fixed-exponent transfer using all sufficiently large prime orders. -/
theorem interval_iff_prime (θ : ℝ) (hθ : 0 ≤ θ) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, intervalDensity 4 n ≤ C * intervalDensity 3 n ^ θ) ↔
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ p : ℕ in atTop, Nat.Prime p →
      groupDensity 4 p ≤ K * groupDensity 3 p ^ θ) := by
  constructor
  · rintro ⟨C, hC, h⟩
    obtain ⟨start, hs⟩ := eventually_atTop.mp h
    refine ⟨4*C*(4:ℝ)^θ, by positivity, eventually_atTop.mpr ⟨2*(start+1), ?_⟩⟩
    intro p hp _
    let n := p/2
    have hn : 0 < n := by dsimp [n]; omega
    have hlo : 2*n ≤ p := by dsimp [n]; omega
    have hhi : p ≤ 4*n := by dsimp [n]; omega
    have hb := hs n (by dsimp [n]; omega)
    have h3 := (at_comparable_scale (k := 3) (by decide) hn hlo hhi).2
    have h4 := (at_comparable_scale (k := 4) (by decide) hn hlo hhi).1
    have hG : 0 ≤ groupDensity 3 p := by unfold groupDensity; positivity
    calc
      groupDensity 4 p ≤ 4 * intervalDensity 4 n := h4
      _ ≤ 4 * (C * intervalDensity 3 n ^ θ) := by gcongr
      _ ≤ 4 * (C * (4 * groupDensity 3 p) ^ θ) := by
        have hh := Real.rpow_le_rpow (intervalDensity_nonneg _ _) h3 hθ
        gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hG]; ring
  · rintro ⟨K, hK, h⟩
    obtain ⟨start, hs⟩ := eventually_atTop.mp h
    refine ⟨4*K*(4:ℝ)^θ, by positivity, eventually_atTop.mpr ⟨start+1, ?_⟩⟩
    intro n hn
    obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*n) (by omega)
    have hhi' : p ≤ 4*n := by omega
    have hb := hs p (by omega) hp
    have h3 := (at_comparable_scale (k := 3) (by decide) (by omega) hlo.le hhi').1
    have h4 := (at_comparable_scale (k := 4) (by decide) (by omega) hlo.le hhi').2
    have hG : 0 ≤ groupDensity 3 p := by unfold groupDensity; positivity
    calc
      intervalDensity 4 n ≤ 4 * groupDensity 4 p := h4
      _ ≤ 4 * (K * groupDensity 3 p ^ θ) := by gcongr
      _ ≤ 4 * (K * (4 * intervalDensity 3 n) ^ θ) := by
        have hh := Real.rpow_le_rpow hG h3 hθ
        gcongr
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (intervalDensity_nonneg _ _)]; ring

end Erdos142Transfer

namespace Erdos142Transfer

open Set.IsAPOfLengthFree

/-- Three evenly spaced positive integers, with the designated middle point. -/
def Centered (T : Finset ℕ) (c : ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ c = a+d ∧ T = {a, a+d, a+2*d}

/-- An assignment of a disjoint three-term progression to each of the centers. -/
structure Packing (A C : Finset ℕ) (T : ℕ → Finset ℕ) : Prop where
  centered : ∀ c ∈ C, Centered (T c) c
  contained : ∀ c ∈ C, T c ⊆ A
  separate : ∀ c ∈ C, ∀ e ∈ C, c ≠ e → Disjoint (T c) (T e)

lemma Centered.mem {T : Finset ℕ} {c : ℕ} (h : Centered T c) : c ∈ T := by
  obtain ⟨a, d, _, rfl, rfl⟩ := h
  simp

lemma progression_or_small {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Finset.Icc 1 n) :
    A.card ≤ maxCard 3 n ∨ ∃ T c, Centered T c ∧ T ⊆ A ∧ T.card = 3 := by
  classical
  by_cases hf : (A : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞)
  · left
    unfold maxCard
    apply le_csSup
    · refine ⟨n, ?_⟩
      rintro _ ⟨S, hS, _, rfl⟩
      simpa using Finset.card_le_card hS
    · exact ⟨A, hA, hf, rfl⟩
  · right
    rw [apFree_iff (by decide : 1 < 3), not_not] at hf
    obtain ⟨a, d, hd, ha⟩ := hf
    refine ⟨{a, a+d, a+2*d}, a+d, ⟨a, d, hd, rfl, rfl⟩, ?_, ?_⟩
    · have h0 := ha 0 (by decide)
      have h1 := ha 1 (by decide)
      have h2 := ha 2 (by decide)
      simpa [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        (show a ∈ A ∧ a+d ∈ A ∧ a+2*d ∈ A from ⟨by simpa using h0, by simpa using h1, h2⟩)
    · have h0 : a ∉ ({a+d, a+2*d} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h1 : a+d ∉ ({a+2*d} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
      rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]

theorem packing_bound (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n) :
    ∃ C T, Packing A C T ∧ A.card ≤ maxCard 3 n + 3*C.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases progression_or_small hA with small | ⟨U, c, hc, hU, hcard⟩
    · exact ⟨∅, fun _ => ∅, ⟨by simp, by simp, by simp⟩, by simpa using small⟩
    · let B := A \ U
      have hb : B ⊆ A := Finset.sdiff_subset
      have hs : B ⊂ A := by
        apply Finset.ssubset_iff_subset_ne.mpr ⟨hb, ?_⟩
        intro eqn
        have hx : c ∈ B := eqn.symm ▸ hU hc.mem
        exact (Finset.mem_sdiff.mp hx).2 hc.mem
      obtain ⟨C, T, pack, hbound⟩ := ih B hs (hb.trans hA)
      have hcC : c ∉ C := by
        intro h
        exact (Finset.mem_sdiff.mp (pack.contained c h ((pack.centered c h).mem))).2 hc.mem
      let T' : ℕ → Finset ℕ := fun x => if x = c then U else T x
      refine ⟨insert c C, T', ⟨?_, ?_, ?_⟩, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · simpa [T'] using hc
        · simpa [T', show x ≠ c by rintro rfl; exact hcC h] using pack.centered x h
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h
        · simpa [T'] using hU
        · simpa [T', show x ≠ c by rintro rfl; exact hcC h] using (pack.contained x h).trans hb
      · have sep (x : ℕ) (hx : x ∈ C) : Disjoint U (T x) := by
          apply Finset.disjoint_left.mpr
          intro z hzU hzT
          exact (Finset.mem_sdiff.mp (pack.contained x hx hzT)).2 hzU
        intro x hx y hy hxy
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · have hy' := Finset.mem_of_mem_insert_of_ne hy (Ne.symm hxy)
          simpa [T', Ne.symm hxy] using sep y hy'
        · have hxc : x ≠ c := fun e => hcC (e ▸ hxC)
          rcases Finset.mem_insert.mp hy with rfl | hy
          · simpa [T', hxc] using (sep x hxC).symm
          · have hyc : y ≠ c := fun e => hcC (e ▸ hy)
            simpa [T', hxc, hyc] using pack.separate x hxC y hy hxy
      · rw [Finset.card_insert_of_notMem hcC]
        have e := Finset.card_sdiff_add_card_eq_card hU
        change B.card + U.card = A.card at e
        omega

/-- Above four times the Roth number, there are disjoint progressions whose three
centers themselves form a nontrivial progression. This applies in particular to 4-AP-free A. -/
theorem nine_point_pattern {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (hsize : 4 * maxCard 3 n < A.card) :
    ∃ a d : ℕ, 0 < d ∧ ∃ T : ℕ → Finset ℕ, Packing A {a, a+d, a+2*d} T := by
  obtain ⟨C, T, h, hbound⟩ := packing_bound n A hA
  have hC : C ⊆ Finset.Icc 1 n := fun c hc => hA (h.contained c hc (h.centered c hc).mem)
  rcases progression_or_small hC with small | ⟨U, c, hc, hU, _⟩
  · omega
  · obtain ⟨a, d, hd, _, rfl⟩ := hc
    exact ⟨a, d, hd, T,
      ⟨fun x hx => h.centered x (hU hx), fun x hx => h.contained x (hU hx),
       fun x hx y hy => h.separate x (hU hx) y (hU hy)⟩⟩

end Erdos142Transfer

namespace Erdos142Transfer

open Filter Set.IsAPOfLengthFree

/-- The real-valued event hypothesis as written by the desk, equivalently on prime-order groups. -/
theorem event_iff_prime :
    (∃ θ C : ℝ, 1/2 < θ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (maxCard 4 n : ℝ) ≤ C * (n : ℝ) * ((maxCard 3 n : ℝ) / (n : ℝ)) ^ θ) ↔
    (∃ θ K : ℝ, 1/2 < θ ∧ 0 < K ∧ ∀ᶠ p : ℕ in atTop, Nat.Prime p →
      groupDensity 4 p ≤ K * groupDensity 3 p ^ θ) := by
  have norm_iff (θ C : ℝ) :
      (∀ᶠ n : ℕ in atTop, (maxCard 4 n : ℝ) ≤ C*n*((maxCard 3 n : ℝ)/n)^θ) ↔
      (∀ᶠ n : ℕ in atTop, intervalDensity 4 n ≤ C*intervalDensity 3 n^θ) := by
    apply Filter.eventually_congr
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hr : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [intervalDensity, div_le_iff₀ hr, mul_right_comm]
  constructor
  · rintro ⟨θ, C, ht, hc, h⟩
    obtain ⟨K, hK, hh⟩ := (interval_iff_prime θ (by linarith)).mp ⟨C, hc, (norm_iff θ C).mp h⟩
    exact ⟨θ, K, ht, hK, hh⟩
  · rintro ⟨θ, K, ht, hK, h⟩
    obtain ⟨C, hc, hh⟩ := (interval_iff_prime θ (by linarith)).mpr ⟨K, hK, h⟩
    exact ⟨θ, C, ht, hc, (norm_iff θ C).mpr hh⟩

/-- All nine entries of the three rows occur, yet there is no four-term AP. -/
theorem nine_point_example :
    (({1, 2, 3, 6, 7, 8, 11, 12, 13} : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
  rw [apFree_iff (by decide : 1 < 4)]
  rintro ⟨a, d, hd, h⟩
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Nat.zero_mul,
    Nat.add_zero, Nat.one_mul] at h0 h1 h2 h3
  omega

end Erdos142Transfer

namespace Erdos142Transfer

open Set.IsAPOfLengthFree

/-- A tile is the union of three disjoint progressions whose middles form a progression. -/
def NineTile (U : Finset ℕ) : Prop :=
  ∃ a d : ℕ, 0 < d ∧ ∃ T : ℕ → Finset ℕ,
    Packing U {a, a+d, a+2*d} T ∧ U = ({a, a+d, a+2*d} : Finset ℕ).biUnion T

/-- Remove disjoint tiles until at most four Roth numbers of points remain.
Every tile remains a subset of A; in particular a four-term-free A has a four-term-free tiled core. -/
theorem tiled_core (n : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 n) :
    ∃ F : Finset (Finset ℕ), (∀ U ∈ F, NineTile U) ∧
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) ∧
      F.biUnion id ⊆ A ∧ A.card ≤ (F.biUnion id).card + 4 * maxCard 3 n := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases hsmall : A.card ≤ 4 * maxCard 3 n
    · exact ⟨∅, by simp, by simp, by simp, by simpa using hsmall⟩
    obtain ⟨a, d, hd, T, pack⟩ := nine_point_pattern hA (by omega)
    let C : Finset ℕ := {a, a+d, a+2*d}
    let U := C.biUnion T
    have hU : U ⊆ A := by
      intro x hx
      obtain ⟨c, hc, hx⟩ := Finset.mem_biUnion.mp hx
      exact pack.contained c hc hx
    have tile : NineTile U := by
      refine ⟨a, d, hd, T, ⟨pack.centered, ?_, pack.separate⟩, rfl⟩
      intro c hc x hx
      exact Finset.mem_biUnion.mpr ⟨c, hc, hx⟩
    have ha : a ∈ U :=
      Finset.mem_biUnion.mpr ⟨a, by simp [C], (pack.centered a (by simp)).mem⟩
    let B := A \ U
    have sub : B ⊆ A := Finset.sdiff_subset
    have hs : B ⊂ A := by
      apply Finset.ssubset_iff_subset_ne.mpr ⟨sub, ?_⟩
      intro e
      exact (Finset.mem_sdiff.mp (show a ∈ B from e.symm ▸ hU ha)).2 ha
    obtain ⟨F, hf, hdis, hB, hsize⟩ := ih B hs (sub.trans hA)
    have sep : Disjoint U (F.biUnion id) := Finset.disjoint_left.mpr
      (fun x hxU hxF => (Finset.mem_sdiff.mp (hB hxF)).2 hxU)
    have each {V : Finset ℕ} (hV : V ∈ F) : Disjoint U V :=
      sep.mono_right (fun x hx => Finset.mem_biUnion.mpr ⟨V, hV, hx⟩)
    refine ⟨insert U F, ?_, ?_, ?_, ?_⟩
    · intro V hV
      rcases Finset.mem_insert.mp hV with rfl | h
      · exact tile
      · exact hf _ h
    · intro V hV W hW hne
      rcases Finset.mem_insert.mp hV with rfl | h
      · exact each (Finset.mem_of_mem_insert_of_ne hW hne.symm)
      · rcases Finset.mem_insert.mp hW with rfl | h'
        · exact (each h).symm
        · exact hdis _ h _ h' hne
    · rw [Finset.biUnion_insert]
      exact Finset.union_subset hU (hB.trans sub)
    · rw [Finset.biUnion_insert, id_eq, Finset.card_union_of_disjoint sep]
      have eqn := Finset.card_sdiff_add_card_eq_card hU
      change B.card + U.card = A.card at eqn
      change A.card ≤ U.card + (F.biUnion id).card + 4 * maxCard 3 n
      omega

end Erdos142Transfer

namespace Erdos142Transfer

open Set.IsAPOfLengthFree

/-- A bound tested solely on disjoint nine-point tiles implies a bound on the upstream
four-term extremal number, with an additive loss of at most four Roth numbers. -/
theorem bound_by_tiled_sets (n M : ℕ)
    (h : ∀ F : Finset (Finset ℕ), (∀ U ∈ F, NineTile U) →
      (∀ U ∈ F, ∀ V ∈ F, U ≠ V → Disjoint U V) →
      F.biUnion id ⊆ Finset.Icc 1 n →
      ((F.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4:ℕ):ℕ∞) →
      (F.biUnion id).card ≤ M) :
    maxCard 4 n ≤ M + 4 * maxCard 3 n := by
  unfold maxCard
  apply csSup_le'
  rintro _ ⟨A, hA, hf, rfl⟩
  obtain ⟨F, htile, hdis, hsub, hcard⟩ := tiled_core n A hA
  have hb := h F htile hdis (hsub.trans hA) (fun V hV hap => hf V (hV.trans hsub) hap)
  exact hcard.trans (Nat.add_le_add_right hb _)

end Erdos142Transfer

namespace Erdos142Transfer

lemma Centered.card {T : Finset ℕ} {c : ℕ} (h : Centered T c) : T.card = 3 := by
  obtain ⟨a, d, hd, rfl, rfl⟩ := h
  have h0 : a ∉ ({a+d, a+2*d} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h1 : a+d ∉ ({a+2*d} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1, Finset.card_singleton]

theorem NineTile.card {U : Finset ℕ} (h : NineTile U) : U.card = 9 := by
  obtain ⟨a, d, hd, T, pack, e⟩ := h
  let C : Finset ℕ := {a, a+d, a+2*d}
  have hC : Centered C (a+d) := ⟨a, d, hd, rfl, rfl⟩
  have hdis : (C : Set ℕ).PairwiseDisjoint T := fun i hi j hj hij => pack.separate i hi j hj hij
  change U = C.biUnion T at e
  rw [e, Finset.card_biUnion hdis]
  calc
    ∑ c ∈ C, (T c).card = ∑ _c ∈ C, (3:ℕ) :=
      Finset.sum_congr rfl (fun c hc => (pack.centered c hc).card)
    _ = 9 := by simp [hC.card]

end Erdos142Transfer

namespace Erdos142Transfer

/-- Two base-five digits from {0,1,2}, regarded as residues modulo 25. -/
def digitTile : Finset ℕ := {0, 1, 2, 5, 6, 7, 10, 11, 12}

lemma tile_forces_zero_residue :
    ∀ a d : Fin 25, (∀ i : Fin 4, ((a.val + i.val*d.val) % 25) ∈ digitTile) → d.val = 0 := by
  decide

/-- Replacing every point of a four-term-free set by a translated copy of the tile
preserves four-term freeness. This identifies a limitation of using the tile alone. -/
theorem digit_block_free {A : Set ℕ} (hA : A.IsAPOfLengthFree ((4 : ℕ) : ℕ∞)) :
    {x : ℕ | x/25 ∈ A ∧ x%25 ∈ digitTile}.IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
  rw [apFree_iff (by decide : 1 < 4)] at hA ⊢
  rintro ⟨a, d, hd, h⟩
  have low (i : Fin 4) : (a%25 + i.val*(d%25))%25 ∈ digitTile := by
    have hz := (h i.val i.isLt).2
    have eqn : (a%25+i.val*(d%25))%25 = (a+i.val*d)%25 :=
      (Nat.mod_modEq a 25).add ((Nat.mod_modEq d 25).mul_left i.val)
    rw [eqn]
    exact hz
  have he := tile_forces_zero_residue ⟨a%25, Nat.mod_lt _ (by decide)⟩
    ⟨d%25, Nat.mod_lt _ (by decide)⟩ low
  change d%25 = 0 at he
  apply hA
  refine ⟨a/25, d/25, by omega, ?_⟩
  intro i hi
  have hh := (h i hi).1
  change (a+i*d)/25 ∈ A at hh
  have hmul : i*d = 25*(i*(d/25)) := by
    calc
      i*d = i*(25*(d/25)) := congrArg (fun z => i*z) (by omega)
      _ = _ := by ac_rfl
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 25)] at hh
  exact hh

end Erdos142Transfer
