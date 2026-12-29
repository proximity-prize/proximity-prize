import ProximityPrize.SubmissionLower.Plain107
import ProximityPrize.SubmissionLower.LinearMotion107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

theorem mixedIndex14 {F : MvPolynomial Coord E} (hm : pderiv 2 (pderiv 3 F)≠0) :
    1≤Clipped.endWeight F ∧ 2≤Bevel.topPair F := by
  have hi := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hm)
  obtain ⟨ν,hν,h⟩ := (mem_vars_iff_mem_support 2).mp hi
  have hh : ν+Finsupp.single 3 1∈F.support := by
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
  have ht := Koala73.Loom.highest Clipped.tag F _ hh
  have ht' := Koala73.Loom.highest DoubleCut.tag F _ hh
  change _ ≤ Clipped.endWeight F at ht
  change _ ≤ Bevel.topPair F at ht'
  rw [Clipped.tag_eq] at ht
  rw [DoubleCut.tag_eq] at ht'
  simp [Finsupp.single_apply] at ht ht'
  have := Finsupp.mem_support_iff.mp h
  omega

theorem Trace.lin14 {gap parity : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hd : 620<D.natDegree)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (hpair : Bevel.topPair H=r) (hs : topSlope H=H.totalDegree+j)
    (hm : Means ρ fam E H (data14 H r 1 gap parity))
    (hE : parity=1 → H.totalDegree≤13 ∧ summit H%2=0)
    (hO : parity=2 → H.totalDegree≤13 ∧ summit H%2=1)
    (hc : sheet.check (data14 H r 1 gap parity) j x=true)
    (hl : x.lower ≤ altitude (131071+D.natDegree) H)
    (hr : altitude (131071+D.natDegree) H ≤ x.upper) : False := by
  let f := data14 H r 1 gap parity
  have htop : Clipped.endWeight (toE H) ≤ 1 := (Clipped.base_top _).le.trans ht
  have hz : Clipped.endWeight (toE H) = 1 := le_antisymm htop (mixedIndex14 hmix).1
  have hz' : Clipped.endWeight H=1 := (Clipped.base_top (E:=E) _).symm.trans hz
  obtain ⟨htest,hcut,hpad,hwin⟩ := Aster71.Step14.Sheet.terms hc
  change sheet.line f j=true at htest
  rw [Aster71.Step14.Sheet.line,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨⟨_,hb₁,hw₁,hj⟩,hpage⟩,hrest⟩ := htest
  obtain ⟨page,permit,hchain⟩ := Affine.linearPage_basic hpage
  have hwin' : x.basic (f.fund j) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
      (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true := hwin
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.basic_sound hwin' (by omega) τ.tight hl hr
    (altitude_degree _ hh.prime.ne_zero)
  have hq : Banner.widthLin (toE H) ≤ 3 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Contact.ord x≤6 := (Koala73.Loom.highest Fin.val (toE H) _ hx).trans
      (hh.full.index.le.trans hu.le)
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag (toE H) _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    rw [Contact.ord_eq] at h₁
    change Banner.tailLin x ≤ 3
    rw [Banner.tail_eqLin]
    omega
  have hw := le_antisymm hq (Plane.mixed_widthLin hmix)
  obtain ⟨L,hL',hAL,φ,hφ,hff⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have hdue := τ.grant g hh hm hd rfl rfl hs (by intro h; cases h) (by intro h; cases h) (fun _ => ⟨hu,ht⟩) (by intro h; cases h) hE hO hμ
  have hpay := Bevel.Window.licensed hguard hr hdue
  have ht₀ : Clipped.endWeight H≤sheet.tip f ∧
      (Clipped.endWeight H=sheet.tip f ∨ sheet.w-Raw.index H≤sheet.z-sheet.tip f) ∧
      Bevel.topPair H≤sheet.edge f ∧
      (Bevel.topPair H=sheet.edge f ∨ sheet.w-Raw.index H≤sheet.p-sheet.edge f) := by
    unfold Aster71.Step14.Sheet.tip Aster71.Step14.Sheet.edge
    by_cases he : sheet.z=sheet.w
    · rw [if_pos he,if_pos he,he,hpad he]
      exact ⟨(Bevel.index_caps H).1,Or.inr le_rfl,(Bevel.index_caps H).2,Or.inr le_rfl⟩
    rw [if_neg he,if_neg he]
    exact ⟨ht,Or.inl hz',hpair.le,Or.inl hpair⟩
  obtain ⟨ht₀,hz₀,hp₀,hp₁⟩ := ht₀
  have allowed (d : ℕ) (hd : d≤x.trim) :
      SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-d⟩ (toE H) := by
    unfold SlopeTrim.FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hs]
    exact ⟨plan.meter.size,plan.meter.width,ht₀.trans plan.meter.cap,hp₀.trans plan.meter.joint,
      plan.meter.sloped.trans (Nat.sub_le_sub_left hd _)⟩
  have hp' : Bevel.topPair (toE H)=r := (SlopeTrim.base_pair _).trans hpair
  have hs' : Bevel.topSlope (toE H)=H.totalDegree+j := (SlopeTrim.base_slope _).trans hs
  have hi' : idx (toE H)=6 := (base_index _).trans hu
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  obtain ⟨table⟩ := g.table
  have hpage' : Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d :=
    hu.symm ▸ page
  have hpermit : LinearPermit H.totalDegree (Raw.index H) sheet.a sheet.w sheet.alt := hu.symm ▸ permit
  by_cases hzero : sheet.cut=0
  · rw [if_pos hzero] at hrest
    rw [Aster71.Step14.Sheet.bare,Bool.and_eq_true,decide_eq_true_eq] at hrest
    have hA : SlopeTrim.FrameBounds.allows ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w⟩ (toE H) :=
      allowed 0 (Nat.zero_le _)
    have hand := SlopeTrim.Bare.direct hrest.1.1 hrest.1.2 hw₁ hb₁ hj hφ
      (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp' hs' hw
    have charge := Nodes.double_bound hand (by decide : 0<9) hrest.2
    obtain ⟨n,hn,y,hy,hroof,h₀⟩ := SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
      (Nat.sub_le _ _) SlopeTrim.linear_ord (bdr:=sheet.fast.cost 5 9) (π:=S.swap sheet.l)
      (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
    rw [hoff] at hy
    have ho : Affine.MixedLin f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
        (sheet.fast.cost 5 9 n) := by
      rw [hu]
      have hk : 3*n/4≤6*sheet.w/(6*radius 6) := by rw [show 6*radius 6=6 by decide];omega
      obtain ⟨s,y,hs,hy,hO⟩ := Affine.line_march page.positive hk hchain
      rw [Nodes.cost,bdr,show 6*radius 5=12 by decide,show 9*n/12=3*n/4 by omega]
      exact ⟨s,y,by omega,hy,hO⟩
    exact rejectMExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
      hpermit htop hmix hw hφ hff ρ h₀ (SlopeTrim.widen_linear hroof) hpage' ho
      τ.tight hstep (fun z hz i j h₁ h₂ => τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
  rw [if_neg hzero] at hrest
  simp only [Aster71.Step14.Sheet.paired,Bool.and_eq_true,decide_eq_true_eq] at hrest
  obtain ⟨⟨hr₂,hz₂,hp₂,hy₂,hY₂,hy₃,hY₃,hg⟩,hnodes⟩ := hrest
  have hA := allowed sheet.cut hcut
  rw [hz₂,hp₂] at hA
  have hp₂' : Bevel.topPair (toE H)=2 := hp'.trans hr₂
  have hand := SlopeTrim.PairOrder.direct page.large hy₂ hY₂ page.residual hy₃ hY₃ hw₁ hb₁ hg
    hφ (base_ne hh.prime.ne_zero) hA (base_degree _) hi' hz hp₂' hs'
  have charge := Nodes.bound hand (by decide : 0<6) hnodes
  let A : SlopeTrim.FrameBounds := ⟨sheet.a,sheet.w,sheet.z,sheet.p,sheet.a+sheet.w-sheet.cut⟩
  have charge' : ∑ t ∈ range (sheet.w+1),SlopeTrim.increment A (A.residual (toE H)) DoubleCut.tag
      (Bevel.topPair (toE H)) t*sheet.fast.cost 6 6 t ≤ sheet.c := by
    unfold A
    rw [hz₂,hp₂]
    exact charge
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := SlopeTrim.weighted_vault hh.toAtom τ.positive ht₀ hz₀ hp₀ hp₁ hs
    (Nat.sub_le_sub_left hcut _) SlopeTrim.tag_ord (bdr:=sheet.fast.cost 6 6) (π:=S.swap sheet.l)
    (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge'
  rw [hoff] at hy
  rw [hz₂,hp₂] at hroof
  have ho : Affine.MixedPair f.lane H.totalDegree (Raw.index H) sheet.alt 0 sheet.l sheet.d n
      (sheet.fast.cost 6 6 n) := by
    rw [hu]
    have hk : 6*n/(6*radius 6)≤6*sheet.w/(6*radius 6) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left 6 hn)
    obtain ⟨s,y,hs,hy,hO⟩ := Affine.line_march page.positive hk hchain
    rw [show 6*radius 6=6 by decide] at hs
    exact ⟨s,y,by omega,hy,hO⟩
  have hW : DoubleCut.spanIndex 2 (toE H)=4 := (SlopeTrim.span_two _).trans (by rw [hp₂'])
  exact rejectPairExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hpermit htop hmix hW hφ hff ρ h₀ (SlopeTrim.widen_tag hroof) hpage' ho
    τ.tight hstep (fun z hz i j h₁ h₂ => τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
