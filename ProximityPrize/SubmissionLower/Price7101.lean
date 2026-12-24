import ProximityPrize.SubmissionLower.Cove7101

/- Adapted from eylonyogev’s 71.00 proof for the 178460 agreement threshold. -/
set_option linter.unusedSectionVars false
set_option Elab.async false
/- GlenCove71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {W : Frame} {p q : Series}
variable {N : ℕ}
theorem glen_sampleRest (W : Frame) (hw : allowsRest W N) (hg : Glen7101 r g t a) (hs : u ⊆ t)
    (hl : N ≤ u.card) : Nonempty (Grid W g u) := by
  obtain ⟨c,T,hT,hproj⟩ := full_fibres W.pos W.wchar (u.image (atJet g))
  have hji : Set.InjOn (atJet g) (t : Set K) := hg.toSprig7101.strand_inj 2
  rw [card_image_of_injOn (hji.mono
    (show (u:Set K) ⊆ (t:Set K) from fun _ hx => hs hx))] at hT
  let p : ℕ → ℚ := fun i => (W.budget : ℚ)^i
  have hbudget : 0 < W.budget := Nat.mul_pos (by decide) W.spos
  have hp (i : ℕ) : 0 < p i := by unfold p;positivity
  have hc : W.budget^3 * 3 < T.card := by
    rw [hT]
    exact Nat.lt_of_lt_of_le hw (Nat.mul_le_mul_right _ hl)
  obtain ⟨P,hcl,_⟩ := Sail.bill.choose (T:=T) (p:=p) (by simp [p]) hp
    (by rw [Sail.axis_size];unfold p;exact_mod_cast hc)
  refine ⟨⟨c,T,P,⟨p,hp,?_,hcl⟩,?_⟩⟩
  · unfold p
    rw [←pow_succ,Nat.sub_add_cancel hcl.positive]
  · intro x hx
    obtain ⟨z,hz,he⟩ := mem_image.mp (hproj x hx)
    exact ⟨z,hz,he.symm⟩
namespace Travel
variable (M : Travel W)
open Screen
theorem glen_capRest (hw : allowsRest W N) (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hs : u ⊆ t)
    (hv : ∀ z ∈ u, (M.field 0).Path (jet g z))
    (hn : ∀ z ∈ u, eval (jet g z) M.base ≠ 0) : u.card < N := by
  by_contra! hl
  obtain ⟨V⟩ := glen_sampleRest W hw hg hs hl
  have hc : OnCurve (atJet g) g V.labels (Sail.gen M.base) M.reader 131072 :=
    fun z hz _ hj => M.read_path (hv z (V.sub hz)) _ hj
  choose F hf he using fun l => W.lift_cost (M.costed l) V.c
  have hx (y : At) (z : K) (hy : project W.wt V.c y = atJet g z) (l : MereScreen7101.Slots71) :
      eval (segPoint group y) (F l) = MereScreen7101.coords71 (atJet g) (Sail.gen M.base) M.reader z l := by
    rw [seg_eval,he,eval_pull,hy]
    rfl
  apply MereScreen7101.by_lift71 hg.toSprig7101 hd hg.full (V.sub.trans hs) hc (s:=W.s) W.spos le_rfl le_rfl
    _ V.dense (by simp [Frame.budget]) hf
  · intro v hh
    obtain ⟨z,hz,y,rfl,hy⟩ := V.labelled v hh
    exact ⟨z,hz,hx y z hy⟩
  · intro z hz
    obtain ⟨y,hy,hy'⟩ := (mem_filter.mp hz).2
    exact ⟨_,hy,hx y z hy'⟩
  · intro y
    obtain ⟨z,hz,hne⟩ := V.different y
    refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,hne⟩
    rw [Sail.to_curve]; exact (map_ne_zero_iff _ injGeneric).mpr (hn z (V.sub hz))
end Travel
namespace Drive
variable (h : Drive W p q)
include h
theorem glen_rejectRest (hr : allowsRest W N) (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hne : p ≠ 0) (ht : p.totalDegree ≤ 48) (hw : WeightCap Fin.val 1 p)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  let U := u.filter fun z => eval (jet g z) p = 0
  have hu := MereRidge7101.glen_margin (u:=U) hg ((filter_subset _ _).trans hsu) hd hne ht hw
    (fun z hz => (mem_filter.mp hz).2)
  have he : (u \ U).card < N := by
    apply Travel.glen_capRest (drive h) hr hg hd (show u \ U ⊆ t from sdiff_subset.trans hsu)
    · exact fun z hz => h.path (hv _ (mem_sdiff.mp hz).1)
    · exact fun z hz he => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,he⟩)
  rw [card_sdiff_of_subset (show U ⊆ u from filter_subset _ _)] at he
  omega
end Drive
variable {f : Quad} {b w : ℕ}
theorem Fraction.glen_avoidRest (hr : allowsRest W N) (h : Fraction b w p q) (hs : Price W b w)
    (hg : Glen7101 r g t a) (hd : a ≤ 131072) (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (hv : ∀ z ∈ u, eval (jet g z) q =
      eval (jet g z) p * Polynomial.derivative (jet g z 2)) : False := by
  have hw : WeightCap Fin.val 1 p := h.dlo.mono (by have := hs.cap;omega)
  have ht : p.totalDegree ≤ 48 := h.den.trans ((Nat.sub_le ..).trans hs.hi)
  have hh : Drive W p q := by
    refine ⟨hs.gain,hs.pace,?_,?_,low_index (ht.trans_lt (by decide)) hw (by decide)⟩
    · intro i
      fin_cases i
      · exact (((WeightCap.of_total h.den).scale _).decrease _ hs.x).mono hs.dx
      · exact ((h.dlo.scale _).decrease _ hs.y).mono hs.dy
    intro i
    fin_cases i
    · exact (((WeightCap.of_total h.num).scale _).decrease _ hs.x).mono hs.nx
    · exact ((h.nlo.scale _).decrease _ hs.y).mono hs.ny
  exact hh.glen_rejectRest hr hg hd hsu hl h.ne ht hw hv
theorem glen_blockedRest (hN : 1000000000000000 ≤ N) (hb : b≤16) (hi : w≤4) (hr : allowsRest W N) (hs : Price W b w) (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hsu : u ⊆ t) (hl : N + 72000000000000 ≤ u.card)
    (ht : f.totalDegree ≤ b) (hw : WeightCap Fin.val w f)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) f = 0) : f = 0 := by
  by_cases hj : (3 : Fin 4) ∈ f.vars
  · obtain ⟨h,he⟩ := separate ht hs.hi hw hs.lo hs.cap hj
    exact (h.glen_avoidRest hr hs hg hd hsu hl fun z hz => he _ _ (hv z hz)).elim
  have he : shrink f = 0 := by
    apply MereRidge7101.glen_sparseOn hg hsu hd (roomRest (by omega : 1000000000000000 ≤ u.card)) (by decide)
      (MereCount7101.weight_cap (shrink_degree (ht.trans hb)) (shrink_weight (hw.mono hi)) (by decide))
    intro z hz
    exact (shrink_eval hj g z).trans (hv z hz)
  rw [← unshrink hj,he,map_zero]
theorem glen_restA_limit (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hsu : u ⊆ t) (hl : 34531829982375001 ≤ u.card)
    (ht : f.totalDegree ≤ 14) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=34459829982375001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    restA_price hg hd hsu hl ht hw hv
theorem glen_restB_limit (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hsu : u ⊆ t) (hl : 68991659964750001 ≤ u.card)
    (ht : f.totalDegree ≤ 7) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=68919659964750001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    restB_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove7101
end
end

/- GlenPrice71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.LakeCove7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
variable {r : I → K} {g : Decoders} {t : Finset K} {a d m n : ℕ} {z : K}
open Sail (Space Forms At Seg ProductRing group gen atJet jet jet0 to_curve)
variable {u : Finset K}
variable {f : Quad}
def crownB : Frame :=
  ⟨![2,9,18],9,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem crownB_price : Price crownB 9 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,crownB,Fin.ext_iff,J]
def firthA : Frame :=
  ⟨![2,8,16],4,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem firthA_price : Price firthA 4 3 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,firthA,Fin.ext_iff,J]
theorem glen_firthA_limit (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hsu : u ⊆ t) (hl : 9972000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 4) (hw : WeightCap Fin.val 3 f)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=9900000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    firthA_price hg hd hsu hl ht hw hv
theorem mere_crownB_limit (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hsu : u ⊆ t) (hl : 82632000000000001 ≤ u.card)
    (ht : f.totalDegree ≤ 9) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=82560000000000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    crownB_price hg hd hsu hl ht hw hv
def delta5 : Frame :=
  ⟨![2,5,10],5,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem delta5_price : Price delta5 5 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,delta5,Fin.ext_iff,J]
theorem delta5_limit (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hsu : u ⊆ t) (hl : 49300328546250001 ≤ u.card)
    (ht : f.totalDegree ≤ 5) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=49228328546250001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    delta5_price hg hd hsu hl ht hw hv
def delta8 : Frame :=
  ⟨![2,8,16],8,by decide,by intro i;fin_cases i <;> decide,
    by intro i;fin_cases i <;> decide,by decide,
    by rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel⟩
theorem delta8_price : Price delta8 8 4 := by
  constructor
  all_goals try (intro i;fin_cases i)
  all_goals norm_num [Frame.cost,colour,group,delta8,Fin.ext_iff,J]
theorem delta8_limit (hg : Glen7101 r g t a) (hd : a ≤ 131072)
    (hsu : u ⊆ t) (hl : 78837325674000001 ≤ u.card)
    (ht : f.totalDegree ≤ 8) (hw : WeightCap Fin.val 4 f)
    (hv : ∀ z ∈ u, eval (MereRidge7101.jet g z) f = 0) : f = 0 :=
  glen_blockedRest (N:=78765325674000001) (by decide) (by decide) (by decide)
    (by rw [allowsRest,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]; decide +kernel)
    delta8_price hg hd hsu hl ht hw hv
end Koala73.Slices.Orbit.LakeCove7101
end
end
