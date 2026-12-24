-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Estuary022

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
/- LakeCount71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCount71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k l B H C D b e n : ℕ}
variable {q f h : Forms}
open Power71 (missed Maximal)
variable {U₀ : Finset K}
abbrev pts (g : Decoders) (t : Finset K) := strand 3 g '' (t:Set K)
theorem count (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : cap C D f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hw : D + 5*C ≤ n) (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power71.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 235900*(n-13)*(235900*(n-13))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hdeg := (support_degree hsub).trans (degree_le hfc.1)
  have hwt : WeightCap Fin.val C p := fun i hi => hfc.2 i (hsub hi)
  by_cases hj : (3 : Fin 4) ∈ p.vars
  · let W := frame n hn hu
    have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
      rw [product]; exact hx
    obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
    rw [card_image_of_injOn ((hg.toPacket.strand_inj 3).mono
      (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
    rw [←hcard] at hsize
    obtain ⟨P,⟨hi⟩⟩ := UpperSelect71.choose hb he
      (by change 0 < 235900*(n-13);omega : 0 < W.budget) T hsize
    by_cases hlarge : 3 ≤ dim P
    · exact LakeAux71.upper (W:=W) (l:=l) (b:=b) (h:=h) hT ht hi hlarge hq hc hv
        (by change 1*B+5*H<_ ;omega) he hb (by change 1*8082+5*3300<_ ;omega) ho hout
    rw [show UpperSelect71.expense b W.budget e (dim P) = W.budget by
      unfold UpperSelect71.expense;split_ifs <;> omega] at hi
    have hproj : ∀ x ∈ T, ∃ z ∈ u, project W.wt c x = LakeRidge71.atJet g z := by
      intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x hx)
      exact ⟨z,hz,he.symm⟩
    let V : LakeRidge71.Cloud W g u := ⟨c,T,P,hi,hproj⟩
    exact LakeRidge71.top_cut71 hg hs hd V (i:=3)
      (LakeRidge71.weight_limit_at hdeg hwt (by change 1*D+5*C≤16+(n-16); omega))
      (fun j _ => Nat.le_of_lt_succ j.isLt)
      (by change 2*(n-16)+5≤2*(n-13);omega) hv' hj
  have hz : LakeCove71.shrink p = 0 := by
    apply LakeRidge71.sparseOn hg hs hd (room hn hu hp hx)
      (by change 2*n+5 ≤ 2*(n+3);omega)
      (LakeRidge71.weight_limit_at (LakeCove71.shrink_degree hdeg) (LakeCove71.shrink_weight hwt)
        (by change 1*D+5*C≤1+n;omega))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv' z hz)
  apply hne
  rw [← LakeCove71.unshrink hj,hz,map_zero]
theorem step (hg : Pond71 r g t a) (hd : a ≤ 131500) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g t l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g t h).card * 1056 ≤
      (235900*(n-13))*(235900*(n-13))*b*(n+1) + (missed g (missed g t h) f).card * 1056 := by
  let u := missed g t h \ missed g (missed g t h) f
  have hs : u ⊆ t := sdiff_subset.trans (show missed g t h ⊆ t from filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := LakeCount71.count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd hs hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g t h).card ≤ u.card + (missed g (missed g t h) f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
theorem flat (hg : Pond71 r g t a) (hd : a ≤ 131500) (hn : 27≤n) (hu : n≤221)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*(n+1))
    (hb : n+1≤b) (hl : 24582 < b*(l+1)) (ho : Maximal g t l h)
    (hf : f ≠ 0) (hc : f.totalDegree + 5*weightedTotalDegree Fin.val f ≤ n) :
    (missed g t h).card * 1056 ≤
      (235900*(n-13))*(235900*(n-13))*b*(n+1) + (missed g t f).card * 1056 := by
  let u := missed g t h \ missed g t f
  have hs : u ⊆ t := sdiff_subset.trans (filter_subset _ _)
  have hv : ∀ z ∈ u, eval (strand 3 g z) f = 0 := by
    intro z hz
    by_contra he
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,he⟩)
  have hw : cap (weightedTotalDegree Fin.val f) f.totalDegree f :=
    ⟨WeightCap.of_total le_rfl,Loom.highest _ _⟩
  have hu' : n≤300 := by omega
  have hcnt := LakeCount71.count (h:=h) (l:=l) (b:=b) (k:=0) (e:=n+1) (n:=n) hg hd hs hs hf hw
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hv z hz)) hf hw hv
    hc hn hu' hp (by omega) (by omega) hb hl ho
    (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).2)
  have hi : (missed g t h).card ≤ u.card + (missed g t f).card := by
    exact card_le_card_sdiff_add_card
  exact (Nat.mul_le_mul_right 1056 hi).trans (by rw [add_mul];exact Nat.add_le_add_right hcnt _)
end Koala73.Slices.Orbit.LakeCount71
end
end

/- LakeFirst71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCount71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h : Forms}
theorem small (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 1000000000000001 ≤ u.card) {p : LakeCove71.Quad}
    (ht : p.totalDegree ≤ 40) (hw : WeightCap Fin.val 2 p)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0) : p = 0 := by
  have hj : (3:Fin 4) ∉ p.vars :=
    LakeCove71.low_index (ht.trans_lt (by decide)) hw (by decide)
  let W := LakeCount71.lower 50 (by decide) (by decide)
  have hroom : W.room u.card := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, W.wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  have he : LakeCove71.shrink p = 0 := by
    apply LakeRidge71.sparseOn hg hs hd hroom (by decide)
      (LakeRidge71.weight_limit_at (LakeCove71.shrink_degree ht) (LakeCove71.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove71.unshrink hj,he,map_zero]
theorem first (g : Decoders) (t : Finset K) (hne : h ≠ 0)
    (ht : h.totalDegree ≤ q) (hw : weightedTotalDegree Fin.val h ≤ w)
    (ban : ∀ {u : Finset K}, u ⊆ t → N+1 ≤ u.card → ∀ {p : LakeCove71.Quad},
      p.totalDegree ≤ q → WeightCap Fin.val w p →
        (∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0) → p = 0) :
    t.card ≤ N + (missed g t h).card := by
  let u := t \ missed g t h
  have hs : u ⊆ t := sdiff_subset
  have hl : u.card < N+1 := by
    by_contra! hl
    obtain ⟨Q,hQ,hsub,he⟩ := descend_jet (Polynomial K) (RatFunc K) h hne
    have hz : ∀ z ∈ u, eval (LakeRidge71.jet g z) Q = 0 := by
      intro z hz
      apply he
      by_contra hx
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,hx⟩)
    have hidx : WeightCap Fin.val (weightedTotalDegree Fin.val h) Q :=
      fun e hq => (Loom.highest Fin.val h) e (hsub hq)
    exact hQ (ban hs hl ((support_degree hsub).trans ht) (hidx.mono hw) hz)
  unfold u at hl
  rw [card_sdiff_of_subset (show missed g t h ⊆ t from filter_subset _ _)] at hl
  omega
theorem cut (hh : Slab71.Block k (pts g t) h) (hw : w ≤ weightedTotalDegree Fin.val h)
    (hq : q ≤ h.totalDegree) :
    Rest71.Cut (pts g t) (pts g (missed g t h)) k w q h := by
  refine ⟨hh,hw,hq,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,(mem_filter.mp hz).1,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (mem_filter.mp hz).2
end Koala73.Slices.Orbit.LakeCount71
end
end

/- DualAmplitude71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dual71
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
theorem primitive (U W : Polynomial K) (hn : U ≠ 0) :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ U = R*A ∧ W = R*D ∧
    R.natDegree + P0.amplitudeDegree A D = P0.amplitudeDegree U W := by
  obtain ⟨A,ha⟩ := gcd_dvd_left U W
  obtain ⟨D,hd⟩ := gcd_dvd_right U W
  have hr : gcd U W ≠ 0 := left_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  have hA : A ≠ 0 := right_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  obtain ⟨x,y,h⟩ := exists_gcd_eq_mul_add_mul U W
  refine ⟨gcd U W,A,D,⟨x,y,?_⟩,ha,hd,?_⟩
  · apply mul_left_cancel₀ hr
    calc
      _ = (gcd U W * A)*x + (gcd U W * D)*y := by ring
      _ = gcd U W * 1 := by rw [←ha,←hd,←h,mul_one]
  unfold P0.amplitudeDegree
  have he : U.natDegree = (gcd U W).natDegree + A.natDegree :=
    (congrArg natDegree ha).trans (natDegree_mul hr hA)
  by_cases hD : D = 0
  · have hW : W = 0 := hd.trans (by rw [hD,mul_zero])
    rw [he,hD,natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact (max_eq_left (by rw [hW,natDegree_zero]; omega)).symm
  have he' : W.natDegree = (gcd U W).natDegree + D.natDegree :=
    (congrArg natDegree hd).trans (natDegree_mul hr hD)
  omega
variable (h : Chord r g t B V F a w)
include h
theorem amplitude :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ F w = R*A ∧ F 1 - F 0 = R*D ∧
      R.natDegree + P0.amplitudeDegree A D = a := by
  have hn : F w ≠ 0 := fun he => h.safe _ h.anchor 0 (by rw [he,eval_zero])
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ t, z ≠ w := by
    by_contra! hh
    have ht := Finset.card_le_one.mpr (show ∀ x ∈ t, ∀ y ∈ t, x = y from
      fun x hx y hy => (hh _ hx).trans (hh _ hy).symm)
    have := h.large
    omega
  have he : C (z-w) * (F 1 - F 0) = F z - F w := by
    rw [h.affine z,h.affine w,map_sub]
    ring
  have hw := natDegree_sub_le (F z) (F w)
  rw [←he,natDegree_C_mul (sub_ne_zero.mpr hz'),h.height _ hz,h.height _ h.anchor,max_self] at hw
  have hq : P0.amplitudeDegree (F w) (F 1 - F 0) = a := by
    rw [P0.amplitudeDegree,h.height _ h.anchor,max_eq_left hw]
  rw [←hq]
  exact primitive _ _ hn
end Koala73.Slices.Orbit.Dual71
end
end

/- DualModel71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dual71
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
structure Realizes (r : I → K) (B V : Polynomial K) (F : Decoders) (a : ℕ) (w : K)
    {u : Words} (M : P1.ModelAt 11304 u ∅) : Prop where
  start : M.shift = w
  plane₀ : M.pencil₀ = 0
  plane₁ : M.pencil₁ = 0
  word : M.word = r
  norm : M.E = normalize B
  residue : M.Q + M.E * (V / M.E) = V
  amplitude : ∀ z, M.factor * M.amplitude z = F z
  fee : M.factor.natDegree + P0.amplitudeDegree M.A₀ M.A₁ = a
theorem model (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11304) :
    ∃ (u : Words) (M : P1.ModelAt 11304 u ∅), Realizes r B V F a w M := by
  obtain ⟨R,A,D,hcop,hA,hD,hfee⟩ := amplitude h
  let E := normalize B
  let Q := V % E
  have hn : E.Monic := monic_normalize h.nonzero
  have hd : E ∣ B := normalize_dvd_iff.mpr (dvd_refl B)
  have he : NoSites E := fun i hi => h.sites i (eval_eq_zero_of_dvd_of_eval_eq_zero hd hi)
  have hR : R ∣ F w := ⟨A,hA⟩
  have hr : NoSites R := fun i hi => h.safe _ h.anchor i (eval_eq_zero_of_dvd_of_eval_eq_zero hR hi)
  have hf := (h.clean w h.anchor).of_isCoprime_of_dvd_left hd
  have hq : IsCoprime Q E := by
    have hv := h.slope.symm.of_isCoprime_of_dvd_right hd
    rw [← EuclideanDomain.mod_add_div V E] at hv
    exact hv.of_add_mul_left_left
  let u₁ (i : I) := (Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i) /
    E.eval (P1.node i)
  let u₀ (i : I) := (R.eval (P1.node i) * A.eval (P1.node i) * r i) / E.eval (P1.node i) - w * u₁ i
  let u : Words := ![u₀,u₁]
  have h₀ : ∀ i, E.eval (P1.node i) * (u 0 i + w * u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      R.eval (P1.node i) * A.eval (P1.node i) * r i := by
    intro i
    change _ * (u₀ i + w*u₁ i - _) = _
    rw [eval_zero,sub_zero]
    unfold u₀
    rw [sub_add_cancel,mul_div_cancel₀ _ (he i)]
  have h₁ : ∀ i, E.eval (P1.node i) * (u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i := by
    intro i
    change _ * (u₁ i - _) = _
    rw [eval_zero,sub_zero]
    exact mul_div_cancel₀ _ (he i)
  have hE : E.natDegree = B.natDegree := natDegree_normalize
  let M : P1.ModelAt 11304 u ∅ := {
    shift := w, pencil₀ := 0, pencil₁ := 0
    pencil₀_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    pencil₁_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    E := E, factor := R, Q := Q, A₀ := A, A₁ := D, word := r
    word_fixed := h.prime
    word_deleted := fun i hi => (Finset.notMem_empty i hi).elim
    E_monic := hn, E_nodes := he, factor_nodes := fun i _ => hr i
    coprime_factor := hf.of_isCoprime_of_dvd_right hR
    offset_proper := degree_mod_lt _ hn.ne_zero, offset_reduced := hq
    adjacent_coprime := (h.sep.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (_root_.map_dvd turn hd)
    amplitudes_primitive := hcop
    first_amplitude_unit := hf.symm.of_isCoprime_of_dvd_left ⟨R,hA.trans (mul_comm ..)⟩
    height_bound := by omega
    first_word := fun i _ => h₀ i, second_word := fun i _ => h₁ i }
  refine ⟨u,M,rfl,rfl,rfl,rfl,rfl,EuclideanDomain.mod_add_div _ _,?_,hfee⟩
  intro z
  change R * (A + C (z-w) * D) = F z
  calc
    _ = F w + C (z-w) * (F 1 - F 0) := by rw [hA,hD]; ring
    _ = F z := by rw [h.affine z,h.affine w,map_sub]; ring
end Koala73.Slices.Orbit.Dual71
end
end

/- DualJoint71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dual71
open Polynomial Koala73.Protocol FrobeniusLocator
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
variable {u : Words} {M : P1.ModelAt 11304 u ∅}
theorem code_bound {P : Polynomial K} (hp : P.degree < P0.k) : P.natDegree ≤ 131071 := by
  by_cases he : P = 0
  · rw [he,natDegree_zero]; decide
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hp)
theorem reduced_bound (M : P1.ModelAt 11304 u ∅) : M.Q.natDegree ≤ M.E.natDegree := by
  by_cases he : M.Q = 0
  · rw [he,natDegree_zero]; exact Nat.zero_le _
  exact (natDegree_lt_natDegree he M.offset_proper).le
theorem nojoint (H : Realizes r B V F a w M) (hb : 0 < B.natDegree)
    {S : Finset I} (hs : 178469 ≤ S.card) :
    ¬(ExtendsOn P1.node (u 0) P0.k S ∧ ExtendsOn P1.node (u 1) P0.k S) := by
  rintro ⟨⟨P,hp,hx⟩,⟨Q,hq,hy⟩⟩
  let W := M.A₀ * Q - M.A₁ * (P + C M.shift * Q)
  have hd : M.E * W = M.A₀ * M.Q := by
    apply sub_eq_zero.mp
    by_contra hn
    have hsz : S.card ≤ (M.E * W - M.A₀ * M.Q).natDegree := by
      apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
      intro i hi
      have h0 := M.first_word i (Finset.notMem_empty _)
      have h1 := M.second_word i (Finset.notMem_empty _)
      rw [H.plane₀,eval_zero,sub_zero] at h0
      rw [H.plane₁,eval_zero,sub_zero] at h1
      simp only [W,eval_sub,eval_add,eval_mul,eval_C,hx i hi,hy i hi]
      linear_combination M.A₀.eval (P1.node i) * h1 - M.A₁.eval (P1.node i) * h0
    have hmax := M.height_bound
    unfold P0.amplitudeDegree at hmax
    have hc : (P + C M.shift * Q).natDegree ≤ 131071 :=
      (natDegree_add_le ..).trans (max_le (code_bound hp) ((natDegree_C_mul_le ..).trans (code_bound hq)))
    have hW : W.natDegree ≤ 142375 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by have := code_bound hq; omega))
        (natDegree_mul_le.trans (by omega))
    have hq' := reduced_bound M
    have hu : (M.E * W - M.A₀ * M.Q).natDegree ≤ 153679 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
    omega
  have he := (M.first_amplitude_unit.mul_left M.offset_reduced).symm.isUnit_of_dvd
    (show M.E ∣ M.A₀ * M.Q from ⟨W,hd.symm⟩)
  have hz := natDegree_eq_zero_of_isUnit he
  rw [H.norm,natDegree_normalize] at hz
  omega
end Koala73.Slices.Orbit.Dual71
end
end

/- DualMark71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dual71
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w z : K}
variable {u : Words} {M : P1.ModelAt 11304 u ∅}
variable (h : Chord r g t B V F a w) (H : Realizes r B V F a w M)
include H in
theorem overhead : M.overhead = (B.natDegree : ℤ) - a := by
  have := H.fee
  rw [P1.ModelAt.overhead,H.norm,natDegree_normalize]
  omega
include h H
theorem quotient (hz : z ∈ t) :
    ∃ P : Polynomial K, M.E * P = C (M.label z) * M.Q + M.factor * M.amplitude z * g z ∧
      P.degree < P0.k := by
  have hd : M.E ∣ C (M.label z) * M.Q + M.factor * M.amplitude z * g z := by
    rw [H.amplitude,P1.ModelAt.label,H.start]
    have h₀ : M.E ∣ C (z-w) * V + F z * g z := by rw [H.norm]; exact normalize_dvd_iff.mpr (h.residue z hz)
    have h₁ : M.E ∣ C (z-w) * (M.E * (V / M.E)) :=
      dvd_mul_of_dvd_right (dvd_mul_right ..) _
    convert dvd_sub h₀ h₁ using 1
    linear_combination C (z-w) * H.residue
  obtain ⟨P,hP⟩ := hd
  refine ⟨P,hP.symm,?_⟩
  by_cases hn : P = 0
  · rw [hn,degree_zero]; exact WithBot.bot_lt_coe _
  have he : M.E.natDegree = B.natDegree := by rw [H.norm,natDegree_normalize]
  have hq := (natDegree_C_mul_le (M.label z) M.Q).trans (reduced_bound M)
  have h₀ : (M.factor * M.amplitude z * g z).natDegree ≤ 131071+B.natDegree := by
    rw [H.amplitude]
    apply natDegree_mul_le.trans
    rw [h.height z hz]
    have := h.price
    have := h.degree z hz
    omega
  have hm := natDegree_add_le (C (M.label z) * M.Q) (M.factor * M.amplitude z * g z)
  rw [hP,natDegree_mul M.E_monic.ne_zero hn] at hm
  apply (natDegree_lt_iff_degree_lt hn).mp
  change P.natDegree < 131072
  omega
theorem mark (hz : z ∈ t) (hm : 178469 ≤ (marks r (g z)).card) :
    Nonempty (P1.MarkAt (A:=178469) M z (g z)) := by
  obtain ⟨P,hP,hk⟩ := quotient h H hz
  have hh (i : I) (hi : i ∈ marks r (g z)) : (g z).eval (P1.node i) = M.word i := by
    rw [H.word]
    exact (Finset.mem_filter.mp hi).2
  have hh' (i : I) (hi : i ∈ marks r (g z)) : P.eval (P1.node i) = u 0 i + z * u 1 i := by
    apply mul_left_cancel₀ (M.E_nodes i)
    have he := congrArg (fun T : Polynomial K => T.eval (P1.node i)) hP
    simp only [P1.ModelAt.amplitude,P1.ModelAt.label,eval_mul,eval_add,eval_C,hh i hi] at he
    have h0 := M.first_word i (Finset.notMem_empty _)
    have h1 := M.second_word i (Finset.notMem_empty _)
    rw [H.plane₀,eval_zero,sub_zero] at h0
    rw [H.plane₁,eval_zero,sub_zero] at h1
    linear_combination he - h0 - (z-M.shift) * h1
  let bad : P1.BadMarkAt 178469 u z := ⟨marks r (g z),P,hm,hk,hh',nojoint H h.width hm⟩
  refine ⟨bad,by simp,h.fixed z hz,Or.inr ?_,hh,?_,?_⟩
  · rw [overhead H]
    change _ ≤ (131072 : ℤ) - 1 + _
    have := h.degree _ hz
    have := h.price
    omega
  · have he := (h.clean z hz).symm.of_isCoprime_of_dvd_right
      (show M.E ∣ B from H.norm.symm ▸ normalize_dvd_iff.mpr (dvd_refl B))
    rw [←H.amplitude] at he
    exact he.of_mul_left_right
  · rw [P1.ModelAt.decoder,H.plane₀,H.plane₁,mul_zero,sub_zero,sub_zero]
    change M.E * P - _ = _
    rw [hP,add_sub_cancel_left]
end Koala73.Slices.Orbit.Dual71
end
end

/- SlopeIdentity71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Twin
open MvPolynomial Finset Module ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {u : Words} {f g : Decoders} {s : Finset K}
variable {ν : Type} [Fintype ν] {w : ν → ℕ} {a b d t h n : ℕ}
open Soft.Twist (p σ)
variable {P Q R : Form3}
open Koala73.Square
variable {T S W : Line u}
open Soft.Twist (primeMap)
theorem reduce71 {t : Finset K} (h : Critical u f t) (hs : Family u f s) :
    ∃ G P Q R : Form3, G ≠ 0 ∧ thin 8 G ∧ Reduced P Q R ∧
      ∀ z ∈ s, value z G ≠ 0 → value z P*f z + value z Q*primeMap f z = value z R := by
  obtain ⟨T,ht⟩ := join h
  have hl : short T := ht
  obtain ⟨ha,hb⟩ := hl.live h
  obtain ⟨G,P,Q,R,hg,hp,hq,hr,hpr⟩ := extract ha T.B T.R
  have hpn : P ≠ 0 := right_ne_zero_of_mul (hp ▸ ha : G*P ≠ 0)
  have hqn : Q ≠ 0 := right_ne_zero_of_mul (hq ▸ hb : G*Q ≠ 0)
  have hthin : thin 8 G := ⟨(deg_le hpn hp 1).trans hl.thinA.1,(deg_le hpn hp 2).trans hl.thinA.2⟩
  refine ⟨G,P,Q,R,hg,hthin,⟨hpr,hpn,hqn,fun i => (small_factor hg hp i).trans (ht.1 i),
    fun i => (small_factor hg hq i).trans (ht.2.1 i),
    fun i => (small_factor hg hr i).trans (ht.2.2 i)⟩,?_⟩
  intro z hz hn
  have hL := hl.allowed.compare hs z hz
  rw [hp,hq,hr,map_mul,map_mul,map_mul,mul_assoc,mul_assoc,←mul_add] at hL
  exact mul_left_cancel₀ hn hL
end Koala73.Slices.Twin
end
end

/- SlopeMark71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
private theorem take_union71 (U : Finset I) (B : I → Finset K) (i : I) (z : K)
    (hi : i ∈ U) (hz : z ∈ B i) : z ∈ U.biUnion B :=
  mem_biUnion.mpr ⟨i,hi,hz⟩
theorem remark71 (h : Family u f s) {G : Form3} (hg : G ≠ 0) (hg' : thin 8 G)
    (hr : Reduced P Q R)
    (he : ∀ z ∈ s, value z G ≠ 0 → value z P*f z + value z Q*primeMap f z = value z R)
    (J : Finset I) (hJ : ∀ i, defect u P Q R i ≠ 0 → i ∈ J)
    (hcost : 8+p*8+J.card*n ≤ s.card-b) (hb : 133021931750570104 ≤ b)
    (hcst : ∀ i, (s.filter (fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0)).card ≤ n) :
    ∃ t ⊆ s, b ≤ t.card ∧ Marked u f t P Q R := by
  let B (i : I) := s.filter fun z => Twin.point z (defect u P Q R i) = 0 ∧ defect u P Q R i ≠ 0
  let E := s.filter fun z => value z G = 0
  let L := E ∪ J.biUnion B
  have hc : L.card ≤ 8+p*8+J.card*n := by
    refine (card_union_le ..).trans (Nat.add_le_add (hg'.few (by decide) hg s) ?_)
    exact card_biUnion_le_card_mul _ _ _ (fun i _ => hcst i)
  have hn (z : K) (hz : z ∈ s \ L) : value z G ≠ 0 := by
    intro hv
    exact (mem_sdiff.mp hz).2 (mem_union.mpr (.inl (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hv⟩)))
  have hd : describes f (s \ L) P Q R :=
    fun z hz => he z (mem_sdiff.mp hz).1 (hn z hz)
  have hmass : b ≤ (s \ L).card := by
    clear hd hn hcst hJ he hr hg' hg h
    have hl := le_card_sdiff L s
    have hp : 0 < 8+p*8+J.card*n := by omega
    omega
  refine ⟨s \ L,sdiff_subset,hmass,Family.sub h (show s \ L ⊆ s from sdiff_subset),hb.trans hmass,hr,?_,hd⟩
  intro z hz i hi
  by_contra hbad
  have hi' : z ∈ B i := mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hit_zero hi (hd z hz),hbad⟩
  have hiu : i ∈ J := hJ i hbad
  have hbi : z ∈ J.biUnion B := take_union71 J B i z hiu hi'
  exact (mem_sdiff.mp hz).2 (mem_union.mpr (.inr hbi))
end Koala73.Slices.Orbit
end
end

/- SlopeCost71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem transfer_cost71 {m : ℕ} (hs : 142007246494427711 ≤ m) :
    8+p*8+(univ : Finset I).card*(8+p*8) ≤ m-133021931750570104 := by
  have hc : (univ : Finset I).card = 262144 := card_univ.trans IRSProfile.card_index
  rw [hc]
  exact (show 8+p*8+262144*(8+p*8) ≤ 142007246494427711-133021931750570104 by decide +kernel).trans
    (Nat.sub_le_sub_right hs 133021931750570104)
end Koala73.Slices.Orbit
end
end

/- DualFrontier71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 40000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Dual71
open Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
def Both (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K)
    (F : Decoders) (a : ℕ) (w : K) : Prop :=
  RetainedShortening.Word 178469 (131071+B.natDegree-a) r g t ∧
  (∀ c ≤ B.natDegree, Chart c w g t) ∧
  ∃ (u : Words) (M : P1.ModelAt 11304 u ∅) (U : P1.FamilyAt 178469 M t),
    Realizes r B V F a w M ∧ M.overhead = (B.natDegree : ℤ)-a ∧ U.scalar = g ∧ M.word = r
theorem both (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11304)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) : Both r g t B V F a w := by
  obtain ⟨u,M,H⟩ := model h hb
  let U : P1.FamilyAt 178469 M t :=
    ⟨g,fun z hz => (mark h H hz (hm z hz)).some,h.inj⟩
  exact ⟨word h hm,fun _ hc => charts h hc,u,M,U,H,overhead H,rfl,H.word⟩
end Koala73.Slices.Orbit.Dual71
namespace Koala71.Slices
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit
open scoped Classical
end Koala71.Slices
end
end

/- RangeSlack71 -/
section
noncomputable section
namespace Research7000.FarShortTerminalCount
open Polynomial Finset
open K1 (K)
open K1_14 (Equation L atMark jetAt)
open K1_14_1 (PoleData CRTLift nodeL MarkResidues)
open K1_14_3 (Surface Parent ProjectedProduct)
open KoalaRect (axisDegree rectGain rectDebit rectSlots)
open KoalaRectAxes (swap)
open Lower6960
open FarShortRescueGeometry (Model Family SurfacePass terminalShape word)
open FarShortTerminal (terminalBank witness bank_checked positive)
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
theorem count_slack71 {u deleted} (M : P1.ModelAt 11304 u deleted) {Γ : Finset K} (F : P1.FamilyAt 178469 M Γ)
    (lo : 5297≤M.E.natDegree) (hi : M.E.natDegree≤11304) :
    Γ.card≤141780000000000000 := by
  classical
  have hlo : 5297≤M.E.natDegree := by omega
  have hhi : M.E.natDegree≤11304 := by omega
  obtain ⟨D,⟨Crt⟩,regular,residues⟩ := Far7000PoleChart.of_family M F
  obtain ⟨paid,S,fee,geom,prod,cover⟩ := FarShortMainGeometry.combined_prefix F Crt hlo hhi regular residues
  by_cases surfaces : S.Nonempty
  · obtain ⟨f,project⟩ := prod surfaces
    obtain ⟨grade,axes⟩ := degrees Crt (word M) hlo hhi geom project
    let T := Γ\paid
    have sub : T⊆Γ := sdiff_subset
    have words : RetainedShortening.Word 178469 142375 M.word F.scalar T := by
      refine ⟨F.distinct.mono sub,?_,?_⟩
      · intro γ hγ
        rcases (F.mark γ (sub hγ)).scalar_degree with zero|degree
        · simp [zero]
        · change ((F.scalar γ).natDegree:ℤ)≤131071+M.overhead at degree
          unfold P1.ModelAt.overhead at degree
          omega
      · intro γ hγ
        let mark:=F.mark γ (sub hγ)
        exact ⟨mark.bad.support,mark.bad.agreement,mark.scalar_hits⟩
    have remain := FarShortRetained.count words M.label (FarShortRescueGeometry.label_injective M) f
      project.positive grade project.separable axes (by
        intro γ hγ
        obtain ⟨mem,out⟩ := mem_sdiff.mp hγ
        obtain ⟨q,hq,on⟩ := (cover γ mem).resolve_left out
        simpa only [jetAt,eval₂_C,coe_eval₂RingHom,atMark] using on _ (project.vanishes q hq))
    have sizes := card_sdiff_add_card_inter Γ paid
    have left : (Γ∩paid).card≤paid.card := card_le_card inter_subset_right
    change T.card+(Γ∩paid).card=Γ.card at sizes
    have final := Nat.add_le_add remain (left.trans fee)
    rw [sizes] at final
    exact final.trans (by decide +kernel)
  · have contain : Γ⊆paid := by
      intro γ hγ
      exact (cover γ hγ).resolve_right (fun ⟨q,hq,_⟩=>surfaces ⟨q,hq⟩)
    exact (card_le_card contain).trans (fee.trans (by decide +kernel))
end Research7000.FarShortTerminalCount
end
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Chord
open Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem pole_slack71 (h : Chord r g t B V F a w)
    (hl : 141780000000000001 ≤ t.card)
    (hm : ∀ z ∈ t, 178469 ≤ (marks r (g z)).card) :
    B.natDegree ≤ 5296 := by
  have hb := h.pin_sum71 (by omega) hm
  obtain ⟨_,_,u,M,U,H,_⟩ := Dual71.both h hb hm
  have he : M.E.natDegree = B.natDegree := by rw [H.norm,Polynomial.natDegree_normalize]
  by_contra! hwide
  have hc := Research7000.FarShortTerminalCount.count_slack71 M U (by omega) (by omega)
  omega
end Koala73.Slices.Orbit.Chord
end
end

/- StreamBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slab71
open Filtration Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Module
open scoped Polynomial Classical
variable {F : Type*} [Field F] {S : Set (Fin (3+1) → F)} {h p : Form F 3}
variable {k : ℕ}
theorem Block.high_first (hk : k ≤ 1800) (hh : Block k S h) : common S 3300 8082 (k+1) h := by
  intro p hp hv
  have he := hh.2 k (by omega) p hp hv
  rwa [show k+1-k=1 by omega,pow_one] at he
theorem Block.high_degree (hk : k ≤ 1800) (hh : Block k S h) (hp : p≠0) (hc : cap 3300 8082 p)
    (hv : ∀ z ∈ S, p ∈ thick z (k+1)) : h.totalDegree ≤ 8082 :=
  (totalDegree_le_of_dvd_of_isDomain (hh.high_first hk _ hc hv) hp).trans (degree_le hc.1)
variable [CharP F 2130706433]
theorem high_maximal (hk : k ≤ 1800) (hp : p≠0) (hc : cap 3300 8082 p) (hv : ∀ z ∈ S, p ∈ thick z (k+1)) :
    ∃ h, Block k S h ∧ ∀ v, Prime v → common S 3300 8082 (k+1) v → v ∣ h := by
  let P : ℕ → Prop := fun n => ∃ h, Block k S h ∧ h.totalDegree=n
  have h0 : P 0 := by
    refine ⟨1,⟨one_ne_zero,?_⟩,totalDegree_one⟩
    intro j hj q hq hx
    rw [one_pow]; exact one_dvd _
  obtain ⟨h,hh,he⟩ := Nat.findGreatest_spec (by decide : 0 ≤ 8082) h0
  refine ⟨h,hh,?_⟩
  intro v hprime hvv
  by_contra hn
  have hrel : IsRelPrime v h := by
    refine (UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hprime.ne_zero).mpr ?_
    intro d hd hd' hdpr
    exact hn ((hdpr.irreducible.associated_of_dvd hprime.irreducible hd).dvd_iff_dvd_left.mp hd')
  have hsmall := (totalDegree_le_of_dvd_of_isDomain (hvv _ hc hv) hp).trans (degree_le hc.1)
  obtain ⟨i,hi⟩ := prime_var hprime
  have hpi := active_partial (by omega : v.totalDegree < 2130706433) hi
  have hu : Block k S (v*h) := by
    refine ⟨mul_ne_zero hprime.ne_zero hh.1,?_⟩
    intro j hj q hq hx
    rw [mul_pow]
    exact hrel.pow.mul_dvd (buffered hq hprime hpi hvv hj hx) (hh.2 j hj q hq hx)
  have hl : Nat.findGreatest P 8082 < (v*h).totalDegree := by
    rw [totalDegree_mul_of_isDomain hprime.ne_zero hh.1,←he]
    have := prime_degree hprime
    omega
  exact Nat.findGreatest_is_greatest hl (hu.high_degree hk hp hc hv) ⟨_,hu,rfl⟩
end Koala73.Slab71
end
end

/- CanvasCount71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71
open Pivot71.Tail.Canvas (combined)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
variable {u U₀ : Finset K} {k l H e : ℕ}
variable {q f h : Forms}
theorem shrink_weight {p : LakeCove71.Quad}
    (hw : WeightCap (combined 5) n p) :
    WeightCap (fun i => 1 + i.val*5) n (LakeCove71.shrink p) := by
  apply hw.substitute LakeCove71.shrink.toRingHom
  · intro c
    change WeightCap _ 0 (rename LakeCove71.drop (C c))
    rw [rename_C]
    exact WeightCap.const _
  intro i
  let v : Fin 3 → ℕ := fun j => 1 + j.val*5
  change WeightCap v (combined 5 i) (rename LakeCove71.drop (MvPolynomial.X i))
  rw [rename_X]
  exact (WeightCap.var (w:=v) _).mono (by fin_cases i <;> decide)
theorem count (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : WeightCap (combined 5) n f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hn : 27≤n) (hu : n≤300)
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power71.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 235900*(n-13)*(235900*(n-13))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hwt : WeightCap (combined 5) n p := fun i hi => hfc i (hsub hi)
  by_cases hj : (3 : Fin 4) ∈ p.vars
  · let W := frame n hn hu
    have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
      rw [product]; exact hx
    obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
    rw [card_image_of_injOn ((hg.toPacket.strand_inj 3).mono
      (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
    rw [←hcard] at hsize
    obtain ⟨P,⟨hi⟩⟩ := UpperSelect71.choose hb he
      (by change 0 < 235900*(n-13);omega : 0 < W.budget) T hsize
    by_cases hlarge : 3 ≤ dim P
    · exact LakeAux71.upper (W:=W) (l:=l) (b:=b) (h:=h) hT ht hi hlarge hq hc hv
        (by change 1*B+5*H<_ ;omega) he hb (by change 1*8082+5*3300<_ ;omega) ho hout
    rw [show UpperSelect71.expense b W.budget e (dim P) = W.budget by
      unfold UpperSelect71.expense;split_ifs <;> omega] at hi
    have hproj : ∀ x ∈ T, ∃ z ∈ u, project W.wt c x = LakeRidge71.atJet g z := by
      intro x hx
      obtain ⟨z,hz,he⟩ := mem_image.mp (hT x hx)
      exact ⟨z,hz,he.symm⟩
    let V : LakeRidge71.Cloud W g u := ⟨c,T,P,hi,hproj⟩
    exact LakeRidge71.top_cut71 hg hs hd V (i:=3)
      (hwt.mono (by change n ≤ 16+(n-16); omega))
      (fun j _ => Nat.le_of_lt_succ j.isLt)
      (by change 2*(n-16)+5≤2*(n-13);omega) hv' hj
  have hz : LakeCove71.shrink p = 0 := by
    apply LakeRidge71.sparseOn hg hs hd (room hn hu hp hx)
      (by change 2*n+5 ≤ 2*(n+3);omega)
      ((shrink_weight hwt).mono (by change n ≤ 1+n;omega))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv' z hz)
  apply hne
  rw [← LakeCove71.unshrink hj,hz,map_zero]
theorem tight_count (hg : Pond71 r g t a) (hd : a ≤ 131500) (hs : u ⊆ t) (ht : u ⊆ U₀)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ z ∈ u, q ∈ thick (strand 3 g z) (k+1))
    (hf : f ≠ 0) (hfc : WeightCap (combined 5) n f) (hfv : ∀ z ∈ u, eval (strand 3 g z) f = 0)
    (hn : 27≤n) (hu : n≤300)
    (hh : B+5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) (ho : Power71.Maximal g U₀ l h)
    (hout : ∀ z ∈ u, eval (strand 3 g z) h ≠ 0) :
    u.card * 1056 ≤ 235900*(n+2)*(235900*(n+2))*b*e := by
  by_contra! hx
  obtain ⟨p,hne,hsub,heq⟩ := descend_jet (Polynomial K) (RatFunc K) f hf
  have hv' : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0 := fun z hz => heq _ (hfv z hz)
  have hwt : WeightCap (combined 5) n p := fun i hi => hfc i (hsub hi)
  let W : LakeRidge71.Scale 3 := ⟨1,5,n-1,n+2,by decide,by omega,by omega,.inr (by omega),
    by omega,by omega,by decide⟩
  have hnz : 0 < u.card := by omega
  obtain ⟨j,hj,hmax⟩ : ∃ j ∈ p.vars, ∀ x ∈ p.vars, x.val ≤ j.val := by
    by_cases hh : p.vars.Nonempty
    · exact ⟨p.vars.max' hh,max'_mem _ hh,fun x hx => le_max' _ _ hx⟩
    have he := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hh)
    obtain ⟨z,hz⟩ := card_pos.mp hnz
    have hx := hv' z hz
    rw [he,eval_C] at hx
    exact (hne (by rw [he,hx,map_zero])).elim
  have hsize : W.budget*W.budget*b*e < u.card * ∏ i, W.wt i := by
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    exact hx
  obtain ⟨c,T,hcard,hT⟩ := full_fibres W.wpos W.wchar (u.image (strand 3 g))
  rw [card_image_of_injOn ((hg.toPacket.strand_inj 3).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hcard
  rw [←hcard] at hsize
  obtain ⟨P,⟨hi⟩⟩ := UpperSelect71.choose hb he
    (by change 0 < 235900*(n+2);omega : 0 < W.budget) T hsize
  by_cases hlarge : 3 ≤ dim P
  · exact LakeAux71.upper (W:=W) (l:=l) (b:=b) (h:=h) hT ht hi hlarge hq hc hv
      (by change 1*B+5*H<_ ;omega) he hb (by change 1*8082+5*3300<_ ;omega) ho hout
  rw [show UpperSelect71.expense b W.budget e (dim P) = W.budget by
    unfold UpperSelect71.expense;split_ifs <;> omega] at hi
  have hproj : ∀ x ∈ T, ∃ z ∈ u, project W.wt c x = LakeRidge71.atJet g z := by
    intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hT x hx)
    exact ⟨z,hz,he.symm⟩
  let V : LakeRidge71.Cloud W g u := ⟨c,T,P,hi,hproj⟩
  exact LakeRidge71.top_cut71 hg hs hd V (i:=j)
    (hwt.mono (by change n ≤ 1+j.val*5+(n-1);omega))
    hmax (by change 2*(n-1)+5≤2*(n+2);omega) hv' hj
end Koala73.Slices.Orbit.Canvas71
end
end

/- CanvasPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open Finset Filtration
attribute [local irreducible] srcCost low volume
def Surplus (W B w b m D q : ℕ) :=
  262144 * (low W m B).card + q ≤ volume W B w b (m*178469) D
theorem Surplus.room {W B w b m D q : ℕ} (h : Surplus W B w b m D q)
    (hq : 0 < q) : Room W B w b m D := by
  unfold Surplus at h
  unfold Room
  omega
theorem surplus (W B w b m D q n x y z u : ℕ)
    (h0 : 4*W ≤ 3*m) (hw : 2*n ≤ W) (hb : W ≤ B) (ht : B+1+n ≤ W+m)
    (hx : Fee.levels W 0 = x) (hy : Wide.agg W m (W+1) = y) (hz : (Tail.shape n).card = z)
    (hu : volume W B w b (m*178469) D = u)
    (hc : 262144*(x*(m*(m+1)/2)) + q ≤ u+262144*(y+z)) : Surplus W B w b m D q := by
  have h := Fee.total W m h0
  have he : ∑ j ∈ range (W+1), Fee.levels W j * Fee.payout m j = y :=
    (Wide.agg_eq W m (W+1)).trans hy
  rw [he,hx] at h
  have hg := bound (m:=m) hw hb ht
  unfold Surplus
  rw [hu]
  omega
end Koala73.Pivot71.Tail.Canvas
end
end

/- CanvasTable71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 54000000
set_option maxRecDepth 48000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Pivot71.Tail.Canvas
open Finset Filtration
attribute [local irreducible] srcCost low volume
def tiny (d v : ℕ) : ℕ :=
  match d with
  | 0 => v
  | 1 => (0x334030c02e502bf029a027602530231021001f001d101b30196017a015f0145012c011400fd00e700d200be00ab0099008800780069005b004e00420037002d0024001c0015000f000a0006000300010000 >>> (16 * v)) % 65536
  | 2 => (0x173e159a140a128e11250fcf0e8b0d590c380b280a2809380857078506c1060b056204c6043603b2033902cb0267020d01bc0174013400fc00cb00a1007d005f0046003200220016000d0007000300010000 >>> (16 * v)) % 65536
  | 3 => (0x5c5754074c4a45193e6d3840328b2d48287124001fef1c3918d815c7130110810e420c400a7608e0077a0640052e0441037502c7023401b90153010000bd0088005f004000290019000e0007000300010000 >>> (16 * v)) % 65536
  | _ => 0
theorem tiny_ok : TableOK tiny 3 40 :=
  tableOK_of_check (by decide +kernel)
theorem volume_fast {W B w b L D : ℕ} (hw : w < 40) (hW : W < 40) :
    volume W B w b L D = fastSource tiny 3 w B L D + fastSource tiny 3 W b L D -
      fastSource tiny 3 w b L D := by
  unfold volume
  rw [fastSource_eq tiny_ok hw,fastSource_eq tiny_ok hW,fastSource_eq tiny_ok hw]
end Koala73.Pivot71.Tail.Canvas
end
end

/- CanvasLast71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Canvas71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open Filtration.Third71 LakeCount71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a D W B w b m n : ℕ}
variable {U₀ : Finset K} {k l H e : ℕ}
variable {q h : Forms}
theorem Jet.last (hj : Jet g t n) (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hn : 27 ≤ n) (hu : n ≤ 300) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hp : 16*((n+3)*(n+3)*(n+12)) ≤ (n-13)*(n-13)*b*e)
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 235900*(n-13)*(235900*(n-13))*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hj
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact Canvas71.count (k:=k) hg hd (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval]; exact hfv _ ⟨z,hs (ht hz),rfl⟩)
    hn hu hp hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
theorem Jet.tight (hj : Jet g t n) (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hn : 27 ≤ n) (hu : n ≤ 300) (hs : U₀ ⊆ t) (ho : Maximal g U₀ l h)
    (hq : q ≠ 0) (hc : cap H B q) (hv : ∀ x ∈ pts g U₀, q ∈ thick x (k+1))
    (hh : B + 5*H < e*(k+1)) (he : 0 < e) (hb : e ≤ b)
    (hl : 24582 < b*(l+1)) :
    (missed g U₀ h).card * 1056 ≤ 235900*(n+2)*(235900*(n+2))*b*e := by
  obtain ⟨f,hf,hfc,hfv⟩ := hj
  have ht : missed g U₀ h ⊆ U₀ := filter_subset _ _
  exact Canvas71.tight_count (k:=k) hg hd (ht.trans hs) ht hq hc
    (fun z hz => hv _ ⟨z,ht hz,rfl⟩) hf hfc
    (fun z hz => by rw [← aeval_eq_eval]; exact hfv _ ⟨z,hs (ht hz),rfl⟩)
    hn hu hh he hb hl ho (fun z hz => (mem_filter.mp hz).2)
end Koala73.Slices.Orbit.Canvas71
end
end

/- EdgeBlock71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 39000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Edge71
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol Filtration
open LakeCount71
open Filtration.Third71
open Power71 (missed Maximal)
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k w q N : ℕ}
variable {f h q₀ : Forms}
variable {l B H b e : ℕ} {U₀ : Finset K}
theorem narrow (hg : Pond71 r g t a) (hd : a ≤ 131500)
    (hs : u ⊆ t) (hl : 200000000000001 ≤ u.card) {p : LakeCove71.Quad}
    (ht : p.totalDegree ≤ 44) (hw : WeightCap Fin.val 2 p)
    (hv : ∀ z ∈ u, eval (LakeRidge71.jet g z) p = 0) : p = 0 := by
  have hj : (3:Fin 4) ∉ p.vars :=
    LakeCove71.low_index (ht.trans_lt (by decide)) hw (by decide)
  let W := LakeCount71.lower 54 (by decide) (by decide)
  have hroom : W.room u.card := by
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, W.wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  have he : LakeCove71.shrink p = 0 := by
    apply LakeRidge71.sparseOn hg hs hd hroom (by decide)
      (LakeRidge71.weight_limit_at (LakeCove71.shrink_degree ht) (LakeCove71.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove71.unshrink hj,he,map_zero]
end Koala73.Slices.Orbit.Edge71
end
end

/- DuneSample71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneFlow71
open Geometry Geometry.Dune71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
abbrev At := J → Generic
abbrev Forms := MvPolynomial J Generic
abbrev Series := MvPolynomial J (Polynomial K)
abbrev ProductRing := MvPolynomial Corners Generic
abbrev wt : J → ℕ := fun _ => 1200
abbrev budget : ℕ := 234600 * 300
abbrev whereJet (g : Decoders) (z : K) : At := atJet (k:=3) g z
theorem pos (i : J) : 0 < wt i := by change 0 < 1200; decide
theorem wchar (i : J) : (wt i : Generic) ≠ 0 :=
  fun hz => Nat.not_dvd_of_pos_of_lt (pos i) (by decide : 1200 < 2130706433)
    ((CharP.cast_eq_zero_iff _ 2130706433 _).mp hz)
theorem lift_cost {p : Forms} {e f : ℕ}
    (hd : WeightCap (fun _ => 1) e p) (hi : WeightCap Fin.val f p)
    (h₁ : 1200*e ≤ 10*n) (h₂ : 1200*f ≤ 6*n) (c : At) :
    ∃ Q : ProductRing, Q.totalDegree ≤ n ∧ tile Q = pull wt c p := by
  apply tile_lift
  · exact (WeightCap.power (a:=fun _ => 1) (t:=wt) (hd.scale 1200) c).mono h₁
  · exact (WeightCap.power (a:=Fin.val) (t:=wt) (hi.scale 1200) c).mono h₂
structure Grid (g : Decoders) (t : Finset K) (b : ℕ) where
  c : At
  T : Finset At
  P : Ideal ProductRing
  dense : Concentrated b (T.image tilePoint) P
  projected : ∀ x ∈ T, ∃ z ∈ t, Geometry.project wt c x = whereJet g z
def rate (_ : ℕ) := budget
theorem grid (hg : Pond71 r g t a) (hs : u ⊆ t)
    (hl : 158572033445250001 ≤ u.card) {f : Series}
    (hn : f ≠ 0) (ht : f.totalDegree ≤ 6) (hi : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) :
    Nonempty (Grid g u budget) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres pos wchar (u.image (whereJet g))
  rw [card_image_of_injOn ((LakeRidge71.injective hg.toPacket).mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => allowance rate i
  have hr (i : ℕ) : 0 < rate i := by unfold rate;decide
  have hp (i : ℕ) : 0 < p i := by unfold p;exact_mod_cast allowance_pos rate hr i
  have hc : allowance rate 3 * 943200 < T.card := by
    rw [hT]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right (∏ i, wt i) hl)
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
    decide +kernel
  let F := pull wt c (MvPolynomial.map toGeneric f)
  have hF : F ≠ 0 :=
    (map_ne_zero_iff _ (pull_injective _ pos _)).mpr
      ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hn)
  have h₁ : WeightCap (fun _ => 1) 7200 F :=
    WeightCap.power (a:=fun _ => 1) (t:=wt) (((WeightCap.of_total ht).mapped toGeneric).scale 1200) c
  have h₂ : WeightCap Fin.val 6000 F :=
    WeightCap.power (a:=Fin.val) (t:=wt) ((hi.mapped toGeneric).scale 1200) c
  have hf : ∀ x ∈ T, eval x F = 0 := by
    intro x hx
    obtain ⟨z,hz,hx'⟩ := mem_image.mp (hproj x hx)
    rw [show F = _ from rfl,eval_pull,←hx']
    exact (to_curve g z f).trans (by rw [hv z hz,map_zero])
  obtain ⟨P,hcl,_⟩ := surface_choose (T:=T) (p:=p) hF h₁ h₂ hf (by simp [p,allowance]) hp
    (by unfold p;exact_mod_cast hc)
  have hv : Concentrated (rate (dim P)) (T.image tilePoint) P := by
    refine ⟨p,hp,?_,hcl⟩
    change (allowance rate (dim P - 1) : ℚ) * rate (dim P) ≤ allowance rate (dim P)
    suffices hh : allowance rate (dim P - 1) * rate (dim P) = allowance rate (dim P)
      by exact_mod_cast hh.le
    conv => rhs; rw [← Nat.sub_add_cancel hcl.positive,allowance,Nat.sub_add_cancel hcl.positive]
  refine ⟨⟨c,T,P,hv,?_⟩⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
  exact ⟨z,hz,he.symm⟩
end Koala73.Slices.Orbit.DuneFlow71
end
end

/- DuneGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneFlow71
open Geometry Geometry.Dune71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
namespace Grid
variable (V : Grid g t budget)
abbrev population := V.T.image (tilePoint)
abbrev sample := sites V.population V.P
def labels : Finset K := t.filter fun z =>
  ∃ x, tilePoint x ∈ V.sample ∧ Geometry.project wt V.c x = whereJet g z
theorem sub : V.labels ⊆ t := filter_subset _ _
theorem labelled (y : Corners → Generic) (hy : y ∈ V.sample) :
    ∃ z ∈ V.labels, ∃ x, y = tilePoint x ∧ Geometry.project wt V.c x = whereJet g z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  obtain ⟨z,hz,hp⟩ := V.projected x hx
  exact ⟨z,mem_filter.mpr ⟨hz,x,hy,hp⟩,x,rfl,hp⟩
include V in
theorem large : ((10:ℕ) : ℚ) < (budget : ℚ) := by norm_num [budget]
include V in
theorem one_lt : 1 < (budget : ℚ) := by norm_num [budget]
include V in
theorem pay_pos : 0 < (budget : ℚ) := by norm_num [budget]
def floor : Ideal (Forms) := V.P.comap (pushTile)
def locus : Ideal (Forms) := downstairs wt V.c V.floor
variable {p : Forms}
theorem identity (ht : WeightCap (fun _ => 1) 1 p) (hi : WeightCap Fin.val 3 p)  (hv : ∀ z ∈ V.labels, eval (whereJet g z) p = 0) : p ∈ V.locus := by
  obtain ⟨Q,hQ,hq⟩ := lift_cost (n:=600) ht hi (by decide) (by decide) V.c
  have hm : Q ∈ V.P := by
    refine V.dense.impose V.pay_pos (by decide : 0 < 1) ?_ ?_
    · intro y hy
      obtain ⟨z,hz,x,rfl,hx⟩ := V.labelled y hy
      rw [thick_one,aeval_eq_eval,tile_eval,hq,eval_pull,hx,hv z hz]
    · rw [Nat.cast_one,mul_one]; exact_mod_cast hQ.trans_lt (show 600 < budget by decide)
  have hm' := tile_mod V.dense V.one_lt V.large Q
  rw [hq] at hm'
  change pushTile (pull wt V.c p) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hm hm'
theorem dim_locus : dim V.locus = dim V.P := by
  rw [locus,down_dim _ pos]
  let g : Forms ⧸ V.floor →ₐ[Generic] ProductRing ⧸ V.P :=
    Ideal.quotientMapₐ V.P (pushTile) le_rfl
  have hg (p : Forms) : g (Ideal.Quotient.mk V.floor p) =
      Ideal.Quotient.mk V.P (pushTile p) := rfl
  apply (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective g _ _).symm
  · apply RingHom.Finite.of_surjective
    intro a
    obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨Ideal.Quotient.mk V.floor (tile P),?_⟩
    exact (Ideal.Quotient.eq.mpr (tile_mod V.dense V.one_lt V.large P)).symm
  · intro a b hab
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hg,hg,Ideal.Quotient.eq] at hab
    rw [Ideal.Quotient.eq]
    change pushTile (u-v) ∈ V.P
    rwa [map_sub]
theorem different (y : K) : ∃ z ∈ V.labels, g z ≠ g y := by
  by_contra! hn
  have hv : 0 < dim V.locus := V.dense.positive.trans_eq V.dim_locus.symm
  obtain ⟨i,hi⟩ := Screen.varying hv (whereJet g)
  apply hi y
  apply V.identity
  · exact ((WeightCap.var _).mono le_rfl).sub ((WeightCap.const _).mono (by decide))
  · exact ((WeightCap.var _).mono (Nat.le_of_lt_succ (show i.val < 4 from i.isLt))).sub
      ((WeightCap.const _).mono (by decide))
  intro z hz
  have he : whereJet g z = whereJet g y := by
    funext l; simp [whereJet,atJet,jet,hn z hz]
  rw [map_sub,eval_X,eval_C,he,sub_self]
end Grid
end Koala73.Slices.Orbit.DuneFlow71
end
end

/- DuneMotion71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneFlow71
open Geometry Geometry.Dune71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
open Motion
def axis : Bool → J → ℕ
  | false => fun _ => 1
  | true => Fin.val
def pace : Bool → ℕ
  | false => 5
  | true => 3
def rise : Bool → ℕ
  | false => 0
  | true => 1
abbrev top : J := Fin.last 3
structure Equation (p : Series) : Prop where
  degree : p.totalDegree ≤ 6
  index : WeightCap Fin.val 5 p
  bare : pderiv top (pderiv top p) = 0
variable {p : Series}
namespace Equation
variable (h : Equation p)
theorem move (i : Bool) (j : J) :
    WeightCap (axis i) (axis i j+rise i) (stride top j) := by
  rw [stride]
  split
  · refine ((WeightCap.var (w:=axis i) _).scal _).mono ?_
    cases i <;> simp [axis,rise]
  exact WeightCap.zero
theorem shift (i : Bool) {q : Series} (hc : WeightCap (axis i) n q) :
    WeightCap (axis i) (n+rise i) (along (stride top) q) := by
  apply ((hc.via (dotC_support q)).mono (Nat.le_add_right ..)).add
  apply WeightCap.sum
  intro j _
  exact hc.pd_mul j (move i j)
include h in
theorem den (i : Bool) :
    WeightCap (axis i) (pace i - rise i) (pderiv top p) := by
  cases i
  · exact (WeightCap.of_total h.degree).pd top
  · exact h.index.pd top
include h in
theorem num (i : Bool) :
    WeightCap (axis i) (axis i top + pace i - rise i) p := by
  cases i
  · exact WeightCap.of_total h.degree
  · exact h.index
def field (h : Equation p) (i : Bool) : Motion (axis i) (pace i) K where
  base := pderiv top p
  drift := along (stride top) (pderiv top p)
  vector := Motion.topStep top (stride top) p
  low := (h.den i).mono (Nat.sub_le ..)
  low' := (shift i (h.den i)).mono (by cases i <;> decide)
  steps := by
    intro j
    rw [Motion.topStep]
    split
    next he =>
      subst j
      exact (shift i (h.num i)).neg.mono (by cases i <;> decide)
    · exact ((move i j).mul (h.den i)).mono (by cases i <;> simp [rise,pace])
theorem path (h : Equation p) (he : eval (jet g z) p = 0) :
    (h.field false).Path (jet g z) := by
  let i := top
  let x := jet g z (k:=3)
  let v := stride i
  have hi : v i = 0 := stride_zero i
  have hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j) := by
    have hcurve : curve i g z = x := by
      funext j
      unfold curve
      rw [ite_eq_left (show j.val ≤ i.val from Nat.le_of_lt_succ j.isLt)]
    rw [← hcurve]
    exact stride_eval i g z
  have hz : eval x p = 0 := he
  constructor
  · change eval x (along v (pderiv i p)) = Polynomial.derivative (eval x (pderiv i p))
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) (pderiv i p)
    rw [←he,along,along,map_add,map_add,map_sum,map_sum]
    apply congrArg (_ + ·)
    refine sum_congr rfl fun j _ => ?_
    by_cases hx : j = i
    · rw [hx,show pderiv i (pderiv i p) = 0 from h.bare,zero_mul,zero_mul]
    rw [map_mul,map_mul,hs j hx]
    simp [u]
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Series)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
end Equation
end Koala73.Slices.Orbit.DuneFlow71
end
end

/- DuneRead71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneFlow71
open Geometry Geometry.Dune71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {p : Series}
namespace Equation
variable (h : Equation p)
open Screen DuneScreen71
def reader (j : ℕ) : Forms :=
  C (toGeneric (Polynomial.C (j.factorial : K)⁻¹)) *
    LakeRidge71.gen ((h.field false).follow (MvPolynomial.X 0) j)
theorem free (j : ℕ) (i : Bool) :
    (h.field false).follow (MvPolynomial.X 0) j = (h.field i).follow (MvPolynomial.X 0) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Motion.follow,Motion.follow,ih];rfl
theorem read_cost (j : ℕ) (i : Bool) :
    WeightCap (axis i) (1+j*pace i) (h.reader j) := by
  rw [reader,h.free j i]
  exact (((h.field i).follow_bound (m:=1) ((WeightCap.var _).mono (by cases i <;> decide)) j).mapped _).scal _
theorem read_path (he : eval (jet g z) p = 0) (j : ℕ) (hj : j ≤ 131247) :
    eval (whereJet g z) (h.reader j) =
      eval (whereJet g z) (LakeRidge71.gen (pderiv top p)) ^ j * toGeneric (Polynomial.hasseDeriv j (g z)) := by
  rw [whereJet,reader,map_mul,eval_C,LakeRidge71.to_curve,Motion.follow_apply _ (h.path he),eval_X,jet0,LakeRidge71.to_curve,
    ←hasse_from_iterate (Early.fac7 (hj.trans_lt (by decide))),map_mul,map_pow,map_mul]
  unfold field
  ring
theorem costed (c : At) (l : Slots71) :
    ∃ Q : ProductRing, Q.totalDegree ≤ width71 3000 600 l ∧
      tile Q = pull wt c (pack71 (LakeRidge71.gen (pderiv top p)) h.reader l) := by
  cases l with
  | none =>
    exact lift_cost ((h.den false).mapped _) ((h.den true).mapped _) (by decide) (by decide) c
  | some l =>
    exact lift_cost (h.read_cost l.val false) (h.read_cost l.val true)
      (by simp only [pace,width71];omega) (by simp only [pace,width71];omega) c
theorem bound (h : Equation p) (hg : Pond71 r g t a) (hd : a ≤ 131247) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, eval (jet g z) p = 0)
    (hn : ∀ z ∈ u, eval (jet g z) (pderiv top p) ≠ 0) :
    u.card < 158572033445250001 := by
  by_contra! hl
  have hp : p ≠ 0 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < u.card by omega)
    intro hx
    apply hn z hz
    rw [hx,map_zero,map_zero]
  obtain ⟨V⟩ := grid hg hs hl hp h.degree h.index hv
  have hc : OnCurve (whereJet g) g V.labels (LakeRidge71.gen (pderiv top p)) h.reader 131247 :=
    fun z hz _ hj => h.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => h.costed V.c l
  have hx (y : At) (z : K) (hy : Geometry.project wt V.c y = whereJet g z) (l : Slots71) :
      eval (tilePoint y) (F l) = coords71 (whereJet g) (LakeRidge71.gen (pderiv top p)) h.reader z l := by
    rw [tile_eval,he,eval_pull,hy]
    rfl
  apply by_lift71 hg.toPacket hd hg.full (V.sub.trans hs) hc (s:=300) (by decide)
    (by decide : 3000 ≤ 10*300) (by decide : 600 ≤ 2*300) _ V.dense (by norm_num [budget]) hf
  · intro v hh
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  · intro z hz
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  · intro y
    obtain ⟨z,hz,hne⟩ := V.different y
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,hne⟩
    rw [whereJet,LakeRidge71.to_curve]
    exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
end Equation
end Koala73.Slices.Orbit.DuneFlow71
end
end

/- DuneSextic71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.DuneFlow71
open Geometry Geometry.Dune71 MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol LakeRidge71
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t u : Finset K} {a k n : ℕ} {z : K}
variable {f : LakeCove71.Quad}
theorem sextic (hg : Pond71 r g t a) (hd : a ≤ 131247)
    (hs : u ⊆ t) (hl : 158772033445250001 ≤ u.card)
    (ht : f.totalDegree ≤ 6) (hw : WeightCap Fin.val 5 f)
    (hv : ∀ z ∈ u, eval (jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · have hn : pderiv 3 f ≠ 0 := fun he => LakeCove71.absent (ht.trans_lt (by decide)) he hj
    have hw' : WeightCap Fin.val 2 (pderiv 3 f) := hw.pd _
    have ht' : (pderiv 3 f).totalDegree ≤ 5 := LakeCove71.total ((WeightCap.of_total ht).pd 3)
    have hb : pderiv 3 (pderiv 3 f) = 0 :=
      pderiv_eq_zero_of_notMem_vars (LakeCove71.low_index (ht'.trans_lt (by decide)) hw' (by decide))
    let U := u.filter fun z => eval (jet g z) (pderiv 3 f) = 0
    have hsmall : U.card ≤ 200000000000000 := by
      by_contra! hu
      apply hn
      exact Edge71.narrow hg (by omega) ((filter_subset _ _).trans hs) hu (ht'.trans (by decide))
        hw' (fun _ hz => (mem_filter.mp hz).2)
    have hbig : 158572033445250001 ≤ (u \ U).card := by
      rw [card_sdiff_of_subset (show U ⊆ u from filter_subset _ _)]; omega
    have law : Equation f := ⟨ht,hw,hb⟩
    exact (hbig.not_gt (law.bound hg hd (sdiff_subset.trans hs)
      (fun z hz => hv z (mem_sdiff.mp hz).1) (fun z hz he =>
        (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)))).elim
  have he : LakeCove71.shrink f = 0 := by
    apply sparseOn hg hs (by omega) (LakeCove71.roomRest (by omega : 1000000000000000 ≤ u.card))
      (by decide) (weight_limit_at (LakeCove71.shrink_degree ht)
        (LakeCove71.shrink_weight hw) (by decide))
    intro z hz
    exact (LakeCove71.shrink_eval hj g z).trans (hv z hz)
  rw [← LakeCove71.unshrink hj,he,map_zero]
end Koala73.Slices.Orbit.DuneFlow71
end
end
