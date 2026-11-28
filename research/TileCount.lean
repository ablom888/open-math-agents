import Erdos142

namespace Erdos142Transfer

open Set.IsAPOfLengthFree

def template22 : Finset ℕ := {0,1,2,5,7,8,9,14,17}

private theorem residue_certificate :
    ∀ a d : Fin 22, (∀ i : Fin 4, ((a.val+i.val*d.val)%22) ∈ template22) → d.val = 0 := by
  decide

def block22 (j : ℕ) : Finset ℕ :=
  template22.image (fun z => 22*(j-1) + 1 + z)

lemma translated_template (b : ℕ) : NineTile (template22.image (fun z => b+z)) := by
  let T : ℕ → Finset ℕ := fun c =>
    if c = b+5 then {b+2,b+5,b+8}
    else if c = b+7 then {b,b+7,b+14} else {b+1,b+9,b+17}
  have hT₁ : T (b+5) = {b+2,b+5,b+8} := by simp [T]
  have hT₂ : T (b+7) = {b,b+7,b+14} := by simp [T]
  have hT₃ : T (b+9) = {b+1,b+9,b+17} := by simp [T]
  have centers : (b+5)+2 = b+7 := by omega
  have last : (b+5)+2*2 = b+9 := by omega
  refine ⟨b+5, 2, by decide, T, ?_, ?_⟩
  · rw [centers, last]
    constructor
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · exact ⟨b+2,3,by decide,rfl,hT₁⟩
      · exact ⟨b,7,by decide,rfl,hT₂⟩
      · exact ⟨b+1,8,by decide,rfl,hT₃⟩
    · intro c hc x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl <;>
        simp_all [template22, Finset.image_insert, Finset.mem_insert, Finset.mem_singleton] <;> tauto
    · intro c hc e he hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc he
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases hc with rfl | rfl | rfl <;> rcases he with rfl | rfl | rfl <;>
        simp_all [T] <;> omega
  · rw [centers, last]
    ext x
    simp [template22, Finset.biUnion_insert, hT₁,hT₂,hT₃, Finset.image_insert]; tauto

def Lift22 (A : Set ℕ) : Set ℕ :=
  {x | 0 < x ∧ (x-1)/22+1 ∈ A ∧ (x-1)%22 ∈ template22}

theorem lift22_free_iff {A : Set ℕ} (hpos : ∀ j ∈ A, 0 < j) :
    (Lift22 A).IsAPOfLengthFree ((4:ℕ):ℕ∞) ↔ A.IsAPOfLengthFree ((4:ℕ):ℕ∞) := by
  rw [apFree_iff (by decide : 1 < 4), apFree_iff (by decide : 1 < 4)]
  apply not_congr
  constructor
  · rintro ⟨a,d,hd,h⟩
    have ha : 0 < a := by simpa using (h 0 (by decide)).1
    have low (i : Fin 4) : ((a-1)%22+i.val*(d%22))%22 ∈ template22 := by
      have e : ((a-1)%22+i.val*(d%22))%22 = ((a-1)+i.val*d)%22 :=
        (Nat.mod_modEq _ 22).add ((Nat.mod_modEq _ 22).mul_left i.val)
      rw [e, show a-1+i.val*d = a+i.val*d-1 by omega]
      exact (h i.val i.isLt).2.2
    have hz := residue_certificate ⟨(a-1)%22, Nat.mod_lt _ (by decide)⟩
      ⟨d%22, Nat.mod_lt _ (by decide)⟩ low
    change d%22 = 0 at hz
    refine ⟨(a-1)/22+1,d/22,by omega,?_⟩
    intro i hi
    have hh := (h i hi).2.1
    have hmul : i*d = 22*(i*(d/22)) := by
      calc
        i*d = i*(22*(d/22)) := congrArg (fun z => i*z) (by omega)
        _ = _ := by ac_rfl
    rwa [show (a+i*d-1)/22+1 = (a-1)/22+1+i*(d/22) by
      rw [show a+i*d-1 = (a-1)+22*(i*(d/22)) by omega, Nat.add_mul_div_left _ _ (by decide : 0 < 22)]
      omega] at hh
  · rintro ⟨a,d,hd,h⟩
    have ha : 0 < a := hpos _ (by simpa using h 0 (by decide))
    refine ⟨22*(a-1)+1,22*d,by omega,?_⟩
    intro i hi
    have hm : i*(22*d) = 22*(i*d) := by ac_rfl
    change 0 < _ ∧ _ ∈ A ∧ _ ∈ template22
    rw [hm]
    refine ⟨by omega, ?_, ?_⟩
    · convert h i hi using 1; omega
    · have hz : (22*(a-1)+1+22*(i*d)-1)%22 = 0 := by omega
      rw [hz]; decide

def TileFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ U ∈ F, NineTile U) ∧ (F : Set (Finset ℕ)).PairwiseDisjoint id ∧
  F.biUnion id ⊆ Finset.Icc 1 n ∧
  ((F.biUnion id : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4:ℕ):ℕ∞)

noncomputable def tileCount (n : ℕ) : ℕ := sSup {t | ∃ F, TileFamily n F ∧ F.card=t}

lemma family_size {n : ℕ} {F : Finset (Finset ℕ)} (h : TileFamily n F) :
    (F.biUnion id).card = 9*F.card := by
  rw [Finset.card_biUnion h.2.1]
  calc
    ∑ u ∈ F, (id u).card = ∑ _u ∈ F, (9:ℕ) := Finset.sum_congr rfl (fun u hu => (h.1 u hu).card)
    _ = _ := by simp [Nat.mul_comm]

private lemma size_le_max {A : Finset ℕ} {n : ℕ} (hA : A ⊆ Finset.Icc 1 n)
    (hf : (A : Set ℕ).IsAPOfLengthFree ((4:ℕ):ℕ∞)) : A.card ≤ maxCard 4 n := by
  unfold maxCard
  apply le_csSup
  · refine ⟨n, ?_⟩
    rintro _ ⟨S, hS, _, rfl⟩
    simpa using Finset.card_le_card hS
  · exact ⟨A,hA,hf,rfl⟩

lemma family_le_count {n : ℕ} {F : Finset (Finset ℕ)} (h : TileFamily n F) :
    F.card ≤ tileCount n := by
  unfold tileCount
  apply le_csSup
  · refine ⟨maxCard 4 n, ?_⟩
    rintro _ ⟨G,hG,rfl⟩
    have hcard := size_le_max hG.2.2.1 hG.2.2.2
    rw [family_size hG] at hcard
    omega
  · exact ⟨F,h,rfl⟩

theorem counting_sandwich (n : ℕ) :
    9*tileCount n ≤ maxCard 4 n ∧ maxCard 4 n ≤ 9*tileCount n + 4*maxCard 3 n := by
  constructor
  · have h : tileCount n ≤ maxCard 4 n / 9 := by
      apply csSup_le'
      rintro _ ⟨G,hG,rfl⟩
      have hb := size_le_max hG.2.2.1 hG.2.2.2
      rw [family_size hG] at hb
      omega
    omega
  · apply bound_by_tiled_sets
    intro F h1 h2 h3 h4
    have good : TileFamily n F := ⟨h1,h2,h3,h4⟩
    rw [family_size good]
    exact Nat.mul_le_mul_left _ (family_le_count good)

private lemma point_data {j x : ℕ} (hj : 0 < j) (hx : x ∈ block22 j) :
    0 < x ∧ (x-1)/22+1 = j ∧ (x-1)%22 ∈ template22 ∧ x ≤ 22*(j-1)+18 := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have hmax : z ≤ 17 := by
    simp [template22] at hz
    omega
  change 0 < 22*(j-1)+1+z ∧ (22*(j-1)+1+z-1)/22+1 = j ∧
    (22*(j-1)+1+z-1)%22 ∈ template22 ∧ 22*(j-1)+1+z ≤ 22*(j-1)+18
  rw [show 22*(j-1)+1+z-1 = z+22*(j-1) by omega,
    Nat.add_mul_div_left _ _ (by decide : 0<22), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show z<22 by omega), Nat.div_eq_of_lt (show z<22 by omega)]
  exact ⟨by omega, by omega, hz, by omega⟩

private lemma first_point (j : ℕ) : 22*(j-1)+1 ∈ block22 j :=
  Finset.mem_image.mpr ⟨0, by decide, rfl⟩

noncomputable def alignedCount (n : ℕ) : ℕ := by
  classical
  exact sSup {t | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 ((n+4)/22) ∧
    ((S.biUnion block22 : Finset ℕ) : Set ℕ).IsAPOfLengthFree ((4:ℕ):ℕ∞) ∧ S.card = t}

private theorem union_eq_lift {S : Finset ℕ} (hpos : ∀ j ∈ S, 0 < j) :
    ((S.biUnion block22 : Finset ℕ) : Set ℕ) = Lift22 S := by
  ext x
  change x ∈ S.biUnion block22 ↔ 0 < x ∧ (x-1)/22+1 ∈ S ∧ (x-1)%22 ∈ template22
  constructor
  · rintro hx
    obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp,he,hd,_⟩ := point_data (hpos j hj) hx
    exact ⟨hp,he.symm ▸ hj,hd⟩
  · rintro ⟨hp,hs,hd⟩
    refine Finset.mem_biUnion.mpr ⟨_,hs,Finset.mem_image.mpr ⟨_,hd,?_⟩⟩
    omega

theorem aligned_exact (n : ℕ) : alignedCount n = maxCard 4 ((n+4)/22) := by
  classical
  unfold alignedCount maxCard
  congr 1
  ext t
  constructor
  · rintro ⟨S,hs,hf,ht⟩
    have hp : ∀ j ∈ S, 0 < j := fun j hj => (Finset.mem_Icc.mp (hs hj)).1
    rw [union_eq_lift hp, lift22_free_iff hp] at hf
    exact ⟨S,hs,hf,ht⟩
  · rintro ⟨S,hs,hf,ht⟩
    have hp : ∀ j ∈ S, 0 < j := fun j hj => (Finset.mem_Icc.mp (hs hj)).1
    exact ⟨S,hs,by rwa [union_eq_lift hp, lift22_free_iff hp],ht⟩

theorem aligned_le_all (n : ℕ) : alignedCount n ≤ tileCount n := by
  classical
  apply csSup_le'
  rintro _ ⟨S,hs,hf,rfl⟩
  have hp : ∀ j ∈ S, 0 < j := fun j hj => (Finset.mem_Icc.mp (hs hj)).1
  have hd {i j : ℕ} (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
      Disjoint (block22 i) (block22 j) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact hne ((point_data (hp i hi) hx).2.1.symm.trans (point_data (hp j hj) hy).2.1)
  let F := S.image block22
  have hsize : F.card = S.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj e
    have hmem := first_point i
    rw [e] at hmem
    exact (point_data (hp i hi) (first_point i)).2.1.symm.trans (point_data (hp j hj) hmem).2.1
  have hu : F.biUnion id = S.biUnion block22 := by
    ext x
    simp [F, Finset.mem_biUnion]
  rw [← hsize]
  apply family_le_count
  refine ⟨?_,?_,?_,?_⟩
  · intro U hU
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hU
    exact translated_template _
  · intro U hU V hV hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hV
    exact hd hi hj (fun e => hne (congrArg block22 e))
  · rw [hu]
    intro x hx
    obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hpos,_,_,hmax⟩ := point_data (hp j hj) hx
    obtain ⟨hj0,hjn⟩ := Finset.mem_Icc.mp (hs hj)
    exact Finset.mem_Icc.mpr ⟨hpos,by omega⟩
  · rwa [hu]

theorem scale22 (n : ℕ) : maxCard 4 n ≤ tileCount (22*n) := by
  have h := aligned_le_all (22*n)
  rwa [aligned_exact, show (22*n+4)/22 = n by omega] at h

/-- q blocks of length n and a boundary of at most t points. -/
lemma bounded_by_blocks {k m n q t : ℕ} (hk : 1 < k) (hw : m ≤ q*n+t) :
    maxCard k m ≤ q*maxCard k n+t := by
  rw [← interval_eq_maxCard hk, ← interval_eq_maxCard hk]
  have hk0 : 0 < k := by omega
  obtain ⟨A, hf, hv⟩ := attained_extremal hk0 m IntervalTriple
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
      change (lo + u i) + (lo + u (i+2)) = (lo + u (i+1)) + (lo + u (i+1))
      omega
  have hlen (j : ℕ) : count B 0 (j*n) ≤ j * interval k n := by
    induction j with
    | zero => simp [count]
    | succ j ih =>
      rw [Nat.succ_mul, Nat.succ_mul, count_split, Nat.zero_add]
      exact Nat.add_le_add ih (hblock _)
  change extremal k m IntervalTriple ≤ _
  rw [← hv, ← he]
  have htot := count_mono_length B 0 hw
  rw [count_split, Nat.zero_add] at htot
  exact htot.trans (Nat.add_le_add (hlen q) (count_le _ _ _))

theorem same_scale (n : ℕ) : maxCard 4 n ≤ 22*tileCount n + 17 := by
  have h := aligned_le_all n
  rw [aligned_exact] at h
  exact (bounded_by_blocks (by decide) (show n ≤ 22*((n+4)/22)+17 by omega)).trans (by omega)

open Filter

/-- An estimate for the number of tiles with exponent θ is equivalent to the requested
estimate with exactly that exponent. Constants are allowed to change. -/
theorem tile_estimate_iff (θ : ℝ) (hθ : 0 ≤ θ) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (tileCount n : ℝ) ≤ K*n*intervalDensity 3 n^θ) ↔
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (maxCard 4 n : ℝ) ≤ C*n*intervalDensity 3 n^θ) := by
  constructor
  · rintro ⟨K, hK, h⟩
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp h
    refine ⟨22*K, by positivity, eventually_atTop.mpr ⟨n₀+1, ?_⟩⟩
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hscale : maxCard 3 (22*n) ≤ 22*maxCard 3 n := by
      simpa using (bounded_by_blocks (k:=3) (m:=22*n) (n:=n) (q:=22) (t:=0) (by decide) (by omega))
    have dens : intervalDensity 3 (22*n) ≤ intervalDensity 3 n := by
      have hscale' : (maxCard 3 (22*n):ℝ) ≤ 22*(maxCard 3 n : ℝ) := by exact_mod_cast hscale
      unfold intervalDensity
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hscale' hn'.le]
    have hp := Real.rpow_le_rpow (intervalDensity_nonneg _ _) dens hθ
    calc
      (maxCard 4 n : ℝ) ≤ tileCount (22*n) := by exact_mod_cast scale22 n
      _ ≤ K*(22*n : ℕ)*intervalDensity 3 (22*n)^θ := hn₀ _ (by omega)
      _ ≤ K*(22*n : ℕ)*intervalDensity 3 n^θ := mul_le_mul_of_nonneg_left hp (by positivity)
      _ = _ := by push_cast; ring
  · rintro ⟨C, hC, h⟩
    refine ⟨C/9, by positivity, ?_⟩
    filter_upwards [h] with n hn
    have h9 : 9*(tileCount n : ℝ) ≤ maxCard 4 n := by exact_mod_cast (counting_sandwich n).1
    nlinarith [h9.trans hn]

end Erdos142Transfer
