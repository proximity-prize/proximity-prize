import ProximityPrize.SubmissionLower.BookSpringLocal7064

set_option autoImplicit false
set_option Elab.async false

section RectMetricRouteIso7054

set_option maxHeartbeats 1750000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

structure Iso where
  n : ℕ
  j : ℕ
  deg : ℕ
  g : ℕ
  k : ℕ
  i : ℕ
  u : ℕ
  d : ℕ
  w : ℕ
  a : ℕ
  D : ℕ
  W : ℕ

def Iso.block (z : Iso) : Cap4 := (z.j,2,1,2)
def Iso.small (z : Iso) := scaleCap4 z.g z.block
def Iso.big (z : Iso) := Slim.box z.D z.W
def Iso.lam (z : Iso) (hi : ℕ) := lamMode1 178818 (131071+hi) z.big
def Iso.K (z : Iso) (hi : ℕ) := Kcost1 178818 (131071+hi) z.big

open Koala7059.Spring (twice)


/-- The last four digits of a carry the ordinary Motion threshold.
Optional more significant blocks store the shorter step, slope and first-row step.
All inequalities for both alternatives are checked independently below. -/
def Iso.anchor (z : Iso) := z.a % 10000
def Iso.early (z : Iso) := if z.a < 10000 then z.g else (z.a / 10000) % 10000
def Iso.slope (z : Iso) := (z.a / 100000000) % 10000
def Iso.first (z : Iso) := z.a / 1000000000000
def Iso.leftD (z : Iso) := z.D+3-z.g*z.j
def Iso.leftW (z : Iso) := z.W+2-z.g*2

structure Reserve (z : Iso) : Prop where
  early : z.early ≤ z.g
  enough : 2*z.n < (z.early+1)*(z.j*z.early+2)
  long : z.slope ≤ z.j*z.early
  upper : 2*z.n < twice z.j z.early (z.slope+1)
  small : z.leftD ≤ z.D
  narrow : z.leftW ≤ z.W
  fitD : z.leftD+z.g*z.j ≤ z.D+3
  fitW : z.leftW+z.g*2 ≤ z.W+2
  odd : z.leftW/2+z.g ≤ z.W/2+1
  quote : Motion.LocalPair.Quote z.j z.leftD z.leftW z.slope (z.j*z.first) (2*z.first)

def Reserve.run (z : Iso) : Bool :=
  (decide (z.early ≤ z.g) && decide (2*z.n < (z.early+1)*(z.j*z.early+2))) &&
  (decide (z.slope ≤ z.j*z.early) && decide (2*z.n < twice z.j z.early (z.slope+1))) &&
  (decide (z.leftD ≤ z.D) && decide (z.leftW ≤ z.W)) &&
  (decide (z.leftD+z.g*z.j ≤ z.D+3) && decide (z.leftW+z.g*2 ≤ z.W+2)) &&
  (decide (z.leftW/2+z.g ≤ z.W/2+1) &&
    Motion.LocalPair.run z.j z.leftD z.leftW z.slope (z.j*z.first) (2*z.first))

lemma Reserve.ok {z : Iso} (h : Reserve.run z) : Reserve z := by
  simp only [Reserve.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc,hd⟩,he,hf⟩,hg,hh⟩,hi,hj⟩ := h
  exact ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,Motion.LocalPair.ok hj⟩

def Permit (z : Iso) := Motion.Offer z.d z.w z.n z.i z.u z.anchor ∧
  (z.early = z.g ∨ Reserve z)
def Permit.run (z : Iso) := Motion.purchase z.d z.w z.n z.i z.u z.anchor &&
  (decide (z.early = z.g) || Reserve.run z)

lemma Permit.ok {z : Iso} (h : Permit.run z) : Permit z := by
  simp only [Permit.run,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  exact ⟨Motion.priced _ _ _ _ _ _ h.1,h.2.imp_right Reserve.ok⟩

structure IsoOK (p : Panel) (hi w r : ℕ) (z : Iso) : Prop where
  large : 2 ≤ z.j
  dCap : p.D ≤ z.deg*z.j
  wCap : p.w ≤ 2*z.deg
  gpos : 1 ≤ z.j*z.g
  gcap : z.j*z.g ≤ z.D
  glim : z.g < p7000
  small : z.D < p7000
  step : 0 < z.k
  steps : z.k ≤ z.j*z.g
  space : 2*z.n < (z.g+1)*(z.j*z.g+2)
  bound : 2*z.n < twice z.j z.g (z.k+1)
  gain : 2*z.deg*z.k < (r+1)*twice z.j z.g z.k
  deg : 64 ≤ z.D
  width : 2 ≤ z.W
  box : z.W ≤ z.D
  co : Permit z
  baseD : z.d ≤ z.D
  baseW : z.w ≤ z.W
  xfit : z.d+z.early*z.j ≤ z.D+3
  yfit : z.w+z.early*2 ≤ z.W+2
  zfit : z.w/2+z.early ≤ z.W/2+1
  guard : 1000*z.lam hi < 129*p7000
  size : z.n < p7000
  coast : p.triple ≤ w*z.n
  pos : 0 < w

def IsoOK.run (p : Panel) (hi w r : ℕ) (z : Iso) : Bool :=
  ((((decide (2 ≤ z.j) &&
    (decide (p.D ≤ z.deg*z.j) &&
    decide (p.w ≤ 2*z.deg))) &&
    (decide (1 ≤ z.j*z.g) &&
    (decide (z.j*z.g ≤ z.D) &&
    decide (z.g < p7000)))) &&
    ((decide (z.D < p7000) &&
    (decide (0 < z.k) &&
    decide (z.k ≤ z.j*z.g))) &&
    (decide (2*z.n < (z.g+1)*(z.j*z.g+2)) &&
    (decide (2*z.n < twice z.j z.g (z.k+1)) &&
    decide (2*z.deg*z.k < (r+1)*twice z.j z.g z.k))))) &&
    (((decide (64 ≤ z.D) &&
    (decide (2 ≤ z.W) &&
    decide (z.W ≤ z.D))) &&
    (Permit.run z &&
    (decide (z.d ≤ z.D) &&
    decide (z.w ≤ z.W)))) &&
    ((decide (z.d+z.early*z.j ≤ z.D+3) &&
    (decide (z.w+z.early*2 ≤ z.W+2) &&
    decide (z.w/2+z.early ≤ z.W/2+1))) &&
    ((decide (1000*z.lam hi < 129*p7000) &&
    decide (z.n < p7000)) &&
    (decide (p.triple ≤ w*z.n) &&
    decide (0 < w))))))

lemma IsoOK.ok (p : Panel) (hi w r : ℕ) (z : Iso) (h : IsoOK.run p hi w r z = true) : IsoOK p hi w r z := by
  simp only [IsoOK.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨large,⟨dCap,wCap⟩⟩,⟨gpos,⟨gcap,glim⟩⟩⟩,⟨⟨small,⟨step,steps⟩⟩,⟨space,⟨bound,gain⟩⟩⟩⟩,⟨⟨⟨deg,⟨width,box⟩⟩,⟨co,⟨baseD,baseW⟩⟩⟩,⟨⟨xfit,⟨yfit,zfit⟩⟩,⟨⟨guard,size⟩,⟨coast,pos⟩⟩⟩⟩⟩ := h
  exact ⟨large,dCap,wCap,gpos,gcap,glim,small,step,steps,space,bound,gain,deg,width,box,Permit.ok co,baseD,baseW,xfit,yfit,zfit,guard,size,coast,pos⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteIso7054

section RectMetricRouteShort7054

set_option maxHeartbeats 1650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

lemma IsoOK.src (v : IsoOK p hi w r z) : Chamber4 z.block := by
  have := v.large
  unfold Chamber4 Iso.block
  dsimp
  omega

lemma IsoOK.placed (v : IsoOK p hi w r z) :
    leCap4 (Slim.box p.D p.w) (scaleCap4 z.deg z.block) := by
  have := v.wCap
  unfold leCap4 Slim.box scaleCap4 Iso.block
  dsimp
  exact ⟨v.dCap,by omega,by omega,by omega⟩

def IsoOK.compress (v : IsoOK p hi w r z) (h : Holds p R₀) (hr : r < p7000) :
    Compress R₀ z.n r z.small z.big := by
  have := v.large
  refine ⟨z.j,z.deg,z.g,z.k,v.large,v.gpos,v.gcap.trans_lt v.small,v.glim,v.gcap,?_,
    ⟨by omega,v.step,v.steps,v.space,v.bound,v.gain⟩,⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,hr⟩
  intro i f hf
  exact ⟨p.a,p.b,(h.size _ _ hf).mono ⟨v.placed,le_rfl⟩ le_rfl⟩


theorem IsoOK.reduction (v : IsoOK p hi w r z) : StrongFit z.small z.big z.n := by
  have hb := v.baseW
  have hy := v.yfit
  have hz := v.zfit
  have fast : StrongFit (scaleCap4 z.early z.block) z.big z.n := by
    refine v.co.1.fit (v.baseD.trans_lt v.small) ?_ (chamber4_scale v.src _) ?_
    · simp only [leCap4,Slim.box,Iso.big]
      exact ⟨v.baseD,hb,by omega,hb⟩
    · simp only [leCap4,addCap4,Slim.box,Iso.big,Iso.block,scaleCap4]
      exact ⟨v.xfit,hy,by omega,by omega⟩
  rcases v.co.2 with heq|hR
  · rw [heq] at fast
    exact fast
  constructor
  intro u del M κ D C hf hv he hu ho
  by_cases h0 : Cover (scaleCap4 z.early z.block) (C.map toPoly3Z)
  · exact fast.certify hf hv he hu h0
  by_cases hp : PricedCurve M z.big C
  · exact ⟨C,z.big,rfl,hp,hv.cap,hv.price⟩
  have := he.finite
  have hbound := (Nat.mul_le_mul_left z.j hR.early).trans v.gcap
  have hpos : 1 ≤ z.j*z.early := by
    have h1 := hR.enough
    have h2 := v.large
    have h3 : 0 < z.early := by
      by_contra! hn
      have he0 : z.early = 0 := by omega
      rw [he0] at h1
      have hn' := he.positive.trans (Nat.cast_le.mp (he.price.trans hu))
      simp only [mul_zero,zero_add,one_mul] at h1
      omega
    exact Nat.mul_pos (by omega) h3
  have ha : Koala7059.Spring.alone (C.map toPoly3Z) (z.j*z.early) := by
    intro g hg hgp
    by_contra hne
    exact hp (hf.short hv hpos (hbound.trans_lt v.small) hbound hg hne hgp)
  have hs := Koala7059.Spring.sparse v.large (hR.early.trans_lt v.glim) ha he.maximal
    (Nat.cast_le.mp (he.price.trans hu)) hR.long hR.enough hR.upper h0
  have hleft : leCap4 (Slim.box z.leftD z.leftW) z.big :=
    ⟨hR.small,hR.narrow,Nat.div_le_div_right hR.narrow,hR.narrow⟩
  obtain ⟨g,hg,hgc,hh⟩ := hR.quote.take hs (hR.small.trans_lt v.small) hleft hf hv he hp
  refine hf.offer hv he (hh.finish he.prime hg hgc (chamber4_scale v.src _) ho ?_)
  have hw := hR.fitW
  have hw' := hR.odd
  simp only [leCap4,addCap4,Slim.box,Iso.big,Iso.small,Iso.block,scaleCap4]
  exact ⟨hR.fitD,hw,by omega,by omega⟩

abbrev IsoOK.last (v : IsoOK p hi w r z) := panel z.D z.W 1 0 v.box

def IsoOK.original (v : IsoOK p hi w r z) (s : Stock p) (u : ℕ) : Ledger :=
  ⟨s.frame s.self (point u 1) v.last,w,(z.K hi:ℚ)/10000,v.pos,by positivity⟩

lemma IsoOK.rate (v : IsoOK p hi w r z) (s : Stock p) (u : ℕ) :
    RateOK (v.original s u).D (v.original s u).rate := by
  refine ⟨s.lead,?_,?_⟩
  · change leClass4 unitClass4 (z.big,1)
    have := v.deg
    have := v.width
    simp only [leClass4,unitClass4,unitCap4,leCap4,Iso.big,Slim.box]
    omega
  change 1 ≤ (z.K hi:ℚ)/10000
  have hh : 89000 ≤ z.K hi := le_max_left _ _
  rw [le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast (show 10000 ≤ z.K hi by omega)

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteShort7054

section RectMetricRouteOrigin7054

set_option maxHeartbeats 1450000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

lemma IsoOK.guardM (v : IsoOK p hi w r z) (hs : M.overhead.toNat ≤ hi) :
    1000*lamMode1 178818 (131071+M.overhead.toNat) z.big < 129*p7000 ∧
    Rect.cost M z.big ≤ (z.K hi:ℚ)/10000 := by
  have hk := Nat.add_le_add_left hs 131071
  refine ⟨(Nat.mul_le_mul_left 1000 (lamMode1_mono_k hk)).trans_lt v.guard,?_⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Kcost1_mono_k hk v.guard)) (by norm_num)

lemma IsoOK.val (v : IsoOK p hi w r z) (s : Stock p) (u : ℕ) (hs : M.overhead.toNat ≤ hi) :
    Valid (v.original s u).D M (v.original s u).rate z.big :=
  ⟨chamber_box v.box,(by exact le_trans (by decide : 1 ≤ 64) v.deg),
    (v.guardM hs).1,⟨⟨le_rfl,le_rfl,le_rfl,le_rfl⟩,Nat.zero_le _⟩,(v.guardM hs).2⟩

lemma IsoOK.crown (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀) (u : ℕ) :
    Crown R₀ (s.frame s.self (point u 1) (point 1 0)) w z.n := by
  refine ⟨s.tri h _ _,s.lead,rfl,?_,v.pos,v.size⟩
  rw [s.cut_fee]
  exact_mod_cast v.coast

def IsoOK.metric (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀)
    (hs : M.overhead.toNat ≤ hi) (hn : n ≤ p.m) (hr : r < p7000)
    (b₁ : Wall R₀ p.m p.e p.i p.j l) (hl : l+p.e*r ≤ n) :
    Metric R₀ M (v.original s p7000) p.m p.e n p.i p.j :=
  ⟨_,z.n,l,r,z.small,z.big,s.tri h _ _,v.rate s p7000,v.crown s h p7000,b₁,
    v.compress h hr,hn,hl,v.val s p7000 hs,v.reduction,point_graph,point_graph⟩

def IsoOK.column (v : IsoOK p hi w r z) (s : Stock p) (h : Holds p R₀)
    (hs : M.overhead.toNat ≤ hi) (hn : n ≤ p.m) (hr : r < p7000)
    (b₁ : Wall R₀ p.m p.e p.i p.j l) (hl : l+p.e*r ≤ n) :
    ColumnMetric R₀ M (v.original s 0) p.m p.e n p.i p.j :=
  ⟨_,z.n,l,r,z.small,z.big,s.tri h _ _,v.rate s 0,v.crown s h 0,b₁,
    v.compress h hr,hn,hl,v.val s 0 hs,v.reduction,le_rfl,le_rfl⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteOrigin7054

section RectMetricRouteSuite7054

set_option maxHeartbeats 1600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

structure Suite where
  p : Panel
  n : ℕ
  n2 : ℕ
  start : ℕ
  marks : ℕ
  marksCol : ℕ
  extra : ℕ
  mu : ℕ
  w₂ : ℕ
  w₃ : ℕ
  col : ℕ
  eta : ℕ
  tail : ℕ
  thin : ℕ
  surface : Iso
  pillar : Iso
  D : ℕ
  W : ℕ
  df : ℕ
  dt : ℕ

abbrev index : ℕ := 1000000000000000
def Suite.volume3 (s : Suite) (j : ℕ) := (j+1)*(j+1-s.p.i)*(j+1-s.p.j)
def Suite.volume4 (s : Suite) := s.volume3 s.p.m * (s.p.m+1-s.n)
def Suite.num (s : Suite) (hi : ℕ) := s.surface.K hi*s.eta
def Suite.den (s : Suite) := 10000*s.w₃
def Suite.dmax (s : Suite) := s.p.quad 0 / (s.eta * p7000)
def Suite.windL (s : Suite) := 2 * ((3 * s.dmax + 1) / 2)
def Suite.windLam (s : Suite) (hi : ℕ) :=
  lamMode1 178818 (131071 + hi) (Slim.box s.windL s.windL)
def Suite.windK (s : Suite) (hi : ℕ) :=
  Kcost1 178818 (131071 + hi) (Slim.box s.windL s.windL)

structure BaseOK (s : Suite) : Prop where
  ep : 0 < s.p.e
  small : s.p.D+s.p.a+s.p.b < p7000
  order : s.p.i ≤ s.p.j
  late : s.p.j ≤ s.start
  sn : s.start ≤ s.n
  nn2 : s.n ≤ s.n2
  fit : s.start+s.p.e*s.marks ≤ s.n2
  fitCol : s.start+s.p.e*s.marksCol ≤ s.n
  step : s.n ≤ s.p.m
  step2 : s.n2 ≤ s.p.m
  ms : s.p.m < 4000
  ml : s.marks < p7000
  mlCol : s.marksCol < p7000
  extra : s.n2+s.p.e*s.extra ≤ s.p.m
  xl : s.extra < p7000
  kp : 0 < s.p.k
  kh : s.p.k ≤ 140
  kd : s.p.D ≤ (s.p.g+1)*s.p.k
  gp : s.p.g < p7000
  gw : s.p.w / 2 ≤ s.p.g
  gi : 2*((s.p.m-s.p.i)+1) ≤ s.p.g+1
  lp : s.p.l < p7000
  zw : s.p.z ≤ s.p.w
  lz : s.p.z ≤ s.p.l+s.p.l
  lj : 2*((s.p.m-s.p.j)+1) ≤ s.p.l+1
  wp : 2 ≤ s.p.w
  we : s.p.w = 2*(s.p.w/2)
  wd : s.p.w ≤ s.p.D
  ap : 0 < s.p.a
  bp : 0 < s.p.b

def BaseOK.run (s : Suite) : Bool :=
  ((((decide (0 < s.p.e) &&
    (decide (s.p.D+s.p.a+s.p.b < p7000) &&
    decide (s.p.i ≤ s.p.j))) &&
    (decide (s.p.j ≤ s.start) &&
    (decide (s.start ≤ s.n) &&
    (decide (s.n ≤ s.n2) &&
    (decide (s.start+s.p.e*s.marks ≤ s.n2) &&
    (decide (s.start+s.p.e*s.marksCol ≤ s.n) &&
    (decide (s.n ≤ s.p.m) &&
    decide (s.n2 ≤ s.p.m)))))))) &&
    ((decide (s.p.m < 4000) &&
    (decide (s.marks < p7000) &&
    (decide (s.marksCol < p7000) &&
    decide (s.n2+s.p.e*s.extra ≤ s.p.m)))) &&
    (decide (s.extra < p7000) &&
    (decide (0 < s.p.k) &&
    decide (s.p.k ≤ 140))))) &&
    (((decide (s.p.D ≤ (s.p.g+1)*s.p.k) &&
    (decide (s.p.g < p7000) &&
    decide (s.p.w / 2 ≤ s.p.g))) &&
    (decide (2*((s.p.m-s.p.i)+1) ≤ s.p.g+1) &&
    (decide (s.p.l < p7000) &&
    decide (s.p.z ≤ s.p.w)))) &&
    ((decide (s.p.z ≤ s.p.l+s.p.l) &&
    (decide (2*((s.p.m-s.p.j)+1) ≤ s.p.l+1) &&
    decide (2 ≤ s.p.w))) &&
    ((decide (s.p.w = 2*(s.p.w/2)) &&
    decide (s.p.w ≤ s.p.D)) &&
    (decide (0 < s.p.a) &&
    decide (0 < s.p.b))))))

lemma BaseOK.ok (s : Suite) (h : BaseOK.run s = true) : BaseOK s := by
  simp only [BaseOK.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ep,⟨small,order⟩⟩,⟨late,⟨sn,⟨nn2,⟨fit,⟨fitCol,⟨step,step2⟩⟩⟩⟩⟩⟩⟩,⟨⟨ms,⟨ml,⟨mlCol,extra⟩⟩⟩,⟨xl,⟨kp,kh⟩⟩⟩⟩,⟨⟨⟨kd,⟨gp,gw⟩⟩,⟨gi,⟨lp,zw⟩⟩⟩,⟨⟨lz,⟨lj,wp⟩⟩,⟨⟨we,wd⟩,⟨ap,bp⟩⟩⟩⟩⟩ := h
  exact ⟨ep,small,order,late,sn,nn2,fit,fitCol,step,step2,ms,ml,mlCol,extra,xl,kp,kh,kd,gp,gw,gi,lp,zw,lz,lj,wp,we,wd,ap,bp⟩

structure RateList (s : Suite) : Prop where
  gate : 10001*s.p.e*s.p.e*s.mu ≤ 10000*s.volume3 s.start
  short : s.p.tri 0 index < s.mu*(p7000*(2*index))
  wide : 0 < s.w₂
  sl : 10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))
  trim : s.p.slice index ≤ s.w₂*(2*index*140)
  clear : s.p.horizon < s.w₂*p7000
  side : 10001*s.p.e*s.p.e*s.col ≤ 10000*s.volume3 s.n
  space : s.p.tri 0 0 < s.col*p7000
  ceiling : 10001*s.p.e*s.w₃ ≤ 10000*s.volume3 s.n
  tailp : 0 < s.tail
  last : 10001*s.p.e*s.p.e*s.p.e*s.tail ≤ 10000*s.volume4
  thinp : 0 < s.thin
  thin : 10001*s.p.e*s.p.e*s.p.e*s.p.e*s.thin ≤ 10000*s.volume4
  total : 10001*s.p.e*s.p.e*s.eta ≤ 10000*s.volume4
  etap : 0 < s.eta
  rescue : s.eta ≤ s.w₃*(s.extra+1)

def RateList.run (s : Suite) : Bool :=
  ((((decide (10001*s.p.e*s.p.e*s.mu ≤ 10000*s.volume3 s.start) &&
    decide (s.p.tri 0 index < s.mu*(p7000*(2*index)))) &&
    (decide (0 < s.w₂) &&
    decide (10001*s.w₂ ≤ 10000*((s.p.j+1)*(s.p.j+1-s.p.i))))) &&
    ((decide (s.p.slice index ≤ s.w₂*(2*index*140)) &&
    decide (s.p.horizon < s.w₂*p7000)) &&
    (decide (10001*s.p.e*s.p.e*s.col ≤ 10000*s.volume3 s.n) &&
    decide (s.p.tri 0 0 < s.col*p7000)))) &&
    (((decide (10001*s.p.e*s.w₃ ≤ 10000*s.volume3 s.n) &&
    decide (0 < s.tail)) &&
    (decide (10001*s.p.e*s.p.e*s.p.e*s.tail ≤ 10000*s.volume4) &&
    decide (0 < s.thin))) &&
    ((decide (10001*s.p.e*s.p.e*s.p.e*s.p.e*s.thin ≤ 10000*s.volume4) &&
    decide (10001*s.p.e*s.p.e*s.eta ≤ 10000*s.volume4)) &&
    (decide (0 < s.eta) &&
    decide (s.eta ≤ s.w₃*(s.extra+1))))))

lemma RateList.ok (s : Suite) (h : RateList.run s = true) : RateList s := by
  simp only [RateList.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨gate,short⟩,⟨wide,sl⟩⟩,⟨⟨trim,clear⟩,⟨side,space⟩⟩⟩,⟨⟨⟨ceiling,tailp⟩,⟨last,thinp⟩⟩,⟨⟨thin,total⟩,⟨etap,rescue⟩⟩⟩⟩ := h
  exact ⟨gate,short,wide,sl,trim,clear,side,space,ceiling,tailp,last,thinp,thin,total,etap,rescue⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSuite7054

section RectMetricRouteSound7054

set_option maxHeartbeats 1450000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

def box3 (d : ℕ) := (d+3)*(d+2)*(d+1)

lemma box3.eq (d : ℕ) : box3 d = 6*(d+3).choose 3 := by
  rw [show 6 = Nat.factorial 3 by decide,← Nat.descFactorial_eq_factorial_mul_choose]
  simp [box3,Nat.descFactorial,mul_assoc]
  ring


structure Sound (s : Suite) (hi : ℕ) : Prop where
  base : BaseOK s
  fees : RateList s
  main : IsoOK s.p hi s.w₃ s.marks s.surface
  col : IsoOK s.p hi s.col s.marksCol s.pillar
  windGuard : s.dmax = 0 ∨ (s.dmax < p7000 ∧ 1000 * s.windLam hi < 129 * p7000)
  big : s.W ≤ s.D
  reach : s.p.D ≤ s.D
  width : s.p.w ≤ s.W
  even : s.W = 2*(s.W/2)
  d : s.num hi*s.surface.D ≤ s.den*s.D
  w : s.num hi*s.surface.W ≤ s.den*s.W
  a : s.num hi ≤ s.den*s.p.a
  fpos : 0 < s.df
  fhi : s.df < p7000
  tpos : 0 < s.dt
  thi : s.dt < p7000
  tlim : 542000*s.dt ≤ p7000
  ample : 6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)
  flex : 6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))

def Sound.run (s : Suite) (hi : ℕ) : Bool :=
  ((((BaseOK.run s &&
    RateList.run s) &&
    (IsoOK.run s.p hi s.w₃ s.marks s.surface &&
    (IsoOK.run s.p hi s.col s.marksCol s.pillar &&
    decide (s.dmax = 0 ∨ (s.dmax < p7000 ∧ 1000 * s.windLam hi < 129 * p7000))))) &&
    ((decide (s.W ≤ s.D) &&
    decide (s.p.D ≤ s.D)) &&
    (decide (s.p.w ≤ s.W) &&
    (decide (s.W = 2*(s.W/2)) &&
    decide (s.num hi*s.surface.D ≤ s.den*s.D))))) &&
    (((decide (s.num hi*s.surface.W ≤ s.den*s.W) &&
    decide (s.num hi ≤ s.den*s.p.a)) &&
    (decide (0 < s.df) &&
    decide (s.df < p7000))) &&
    ((decide (0 < s.dt) &&
    decide (s.dt < p7000)) &&
    (decide (542000*s.dt ≤ p7000) &&
    (decide (6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)) &&
    decide (6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))))))))

lemma Sound.ok (s : Suite) (hi : ℕ) (h : Sound.run s hi = true) : Sound s hi := by
  simp only [Sound.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨base,fees⟩,⟨main,⟨col,wg⟩⟩⟩,⟨⟨big,reach⟩,⟨width,⟨even,d⟩⟩⟩⟩,⟨⟨⟨w,a⟩,⟨fpos,fhi⟩⟩,⟨⟨tpos,thi⟩,⟨tlim,⟨ample,flex⟩⟩⟩⟩⟩ := h
  exact ⟨BaseOK.ok _ base,RateList.ok _ fees,IsoOK.ok _ _ _ _ _ main,IsoOK.ok _ _ _ _ _ col,wg,big,reach,width,even,d,w,a,fpos,fhi,tpos,thi,tlim,ample,flex⟩

lemma BaseOK.stock (h : BaseOK s) : Stock s.p := ⟨h.wp,h.we,h.wd,h.ap,h.bp⟩
lemma BaseOK.jn (h : BaseOK s) : s.p.j ≤ s.n := h.late.trans h.sn
lemma BaseOK.good (h : BaseOK s) : Good s.p :=
  ⟨h.ep,h.small,h.order,h.jn.trans h.step,(h.jn.trans h.step).trans_lt h.ms,
   h.kp,h.kh,h.kd,h.gp,h.gw,h.gi,h.lp,h.zw,h.lz,h.lj⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteSound7054

section RectMetricRouteGuards7054

set_option maxHeartbeats 1750000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

abbrev Sound.stock (u : Sound s hi) := u.base.stock
abbrev Stock.ray (x : Stock p) (i j : ℕ) := x.frame x.self (basic i j) (basic i j)
abbrev Stock.post (x : Stock p) (i : ℕ) :=
  x.frame (point p7000 1) (basic i 0) (basic i 0)
abbrev Stock.sky (x : Stock p) := x.frame (basic 1 1) (basic 1 1) (basic 1 1)

lemma Stock.ends (x : Stock p) (i j : ℕ) :
    ∀ k ∈ ({3,4} : Finset (Fin 5)), (x.ray i j).c k = (ray3,i) ∧
      (x.ray i j).b k = j := by
  intro k hk
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl <;> exact ⟨rfl,rfl⟩

def Sound.wall (u : Sound s hi) (h : Holds s.p R₀) :
    Wall R₀ s.p.m s.p.e s.p.i s.p.j s.start := by
  have hb := u.base
  refine ⟨u.stock.ray 0 index,index,s.mu,hb.order.trans hb.late,hb.late,hb.sn.trans hb.step,
    (hb.sn.trans hb.step).trans_lt hb.ms,hb.ep,h.strong,u.stock.tri h _ _,
    u.stock.ends _ _,u.fees.gate,?_⟩
  rw [Stock.ray,u.stock.triple_fee]
  exact_mod_cast u.fees.short

lemma Sound.slice (u : Sound s hi) (h : Holds s.p R₀) :
    SliceBudget R₀ (u.stock.post 1) (u.stock.post index) u.stock.sky s.w₂ index := by
  have ht : 0 < index := by decide
  refine ⟨⟨u.stock.pair h _ _ _,⟨u.stock.lead,rfl,rfl,rfl,rfl⟩,point_graph⟩,
    ⟨u.stock.pair h _ _ _,⟨u.stock.lead,?_,?_,rfl,rfl⟩,point_graph⟩,?_,
    u.stock.pair h _ _ _,u.fees.wide,ht,?_,?_⟩
  · change (ray3,index) = yard index
    simp [yard,addClass4,scaleClass4,J0Class4,ray3,addCap4,scaleCap4,UClass4]
  · change (ray3,index) = yard index
    simp [yard,addClass4,scaleClass4,J0Class4,ray3,addCap4,scaleCap4,UClass4]
  · intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩
  · rw [Stock.post,u.stock.pair_fee]
    exact_mod_cast u.fees.trim
  rw [Stock.sky,u.stock.sky_fee]
  exact_mod_cast u.fees.clear

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteGuards7054

section RectMetricRouteBooks7054

set_option maxHeartbeats 2150000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

def Sound.one (u : Sound s hi) : Ledger :=
  ⟨u.stock.ray 1 1,1,1,by decide,by norm_num⟩

def Sound.flat (u : Sound s hi) : Ledger :=
  ⟨u.stock.ray index 0,s.col,542000*s.df/(2*index:ℚ),u.col.pos,by positivity⟩

def Sound.shared (u : Sound s hi) : Ledger :=
  ⟨u.stock.frame u.stock.self (point p7000 1) (panel s.D s.W s.p.a s.p.b u.big),
    s.w₃,(s.w₃:ℚ)/s.eta,u.main.pos,by positivity⟩

def Sound.thin (u : Sound s hi) : Ledger :=
  ⟨u.stock.frame u.stock.self u.stock.self (basic 1 1),s.thin,1,u.fees.thinp,by norm_num⟩

def Sound.windCap (u : Sound s hi) : Bounds :=
  u.stock.frame u.stock.self u.stock.self (point 1 1)

def Sound.endSlab (u : Sound s hi) : Slab :=
  if s.dmax = 0 then point 1 1 else panel s.windL s.windL 0 0 le_rfl

def Sound.endFee (u : Sound s hi) : Ledger :=
  ⟨u.stock.frame u.stock.self u.stock.self u.endSlab,
   s.eta,
   if s.dmax = 0 then 0 else (s.windK hi : ℚ) / 10000,
   u.fees.etap,
   by split <;> positivity⟩

lemma Sound.endFee_w (u : Sound s hi) : u.endFee.w = s.eta := rfl

lemma Sound.endFee_rows (u : Sound s hi) (h : Holds s.p R₀) : fourRows R₀ u.endFee.D :=
  u.stock.quad h u.endSlab

private lemma frame_c0 (h : Stock p) (r s t : Slab) : (h.frame r s t).c 0 = p.slot := rfl
private lemma frame_c4 (h : Stock p) (r s t : Slab) : (h.frame r s t).c 4 = t.cls := rfl

lemma Sound.endFee_lead (u : Sound s hi) : leClass4 unitClass4 (u.endFee.D.c 0) := by
  change leClass4 unitClass4 ((u.stock.frame u.stock.self u.stock.self u.endSlab).c 0)
  rw [frame_c0]
  exact u.stock.lead

lemma Sound.wind_ok (u : Sound s hi) (hs : M.overhead.toNat ≤ hi) :
    WindOK M u.endFee u.windCap := by
  by_cases hz : s.dmax = 0
  · left
    rw [Sound.windCap, u.stock.bare_fee, u.endFee_w, ← Nat.cast_mul]
    have hpos : 0 < s.eta * p7000 := Nat.mul_pos u.fees.etap (by decide)
    have hlt : s.p.quad 0 < s.eta * p7000 := (Nat.div_eq_zero_iff.mp hz).resolve_left hpos.ne'
    exact Nat.cast_lt.mpr hlt
  · right
    obtain ⟨hd_lt, hlam⟩ := u.windGuard.resolve_left hz
    have hpos : 0 < s.eta * p7000 := Nat.mul_pos u.fees.etap (by decide)
    have hlt : s.p.quad 0 < (s.dmax + 1) * (s.eta * p7000) := by
      rw [mul_comm]
      exact Nat.lt_mul_div_succ (s.p.quad 0) hpos
    have hhk := Nat.add_le_add_left hs 131071
    have hlamM : 1000 * lamMode1 178818 (131071 + M.overhead.toNat) (Slim.box s.windL s.windL) < 129 * p7000 :=
      (Nat.mul_le_mul_left 1000 (lamMode1_mono_k hhk)).trans_lt hlam
    have hKM : Rect.cost M (Slim.box s.windL s.windL) ≤ (s.windK hi : ℚ) / 10000 :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (Kcost1_mono_k hhk hlam)) (by norm_num)
    have hposL : 1 ≤ (Slim.box s.windL s.windL).1 := by
      change 1 ≤ s.windL; unfold Suite.windL; omega
    have harea : area u.windCap < ((s.dmax + 1 : ℕ) : ℚ) * ((u.endFee.w : ℚ) * p7000) := by
      rw [Sound.windCap, u.stock.bare_fee, u.endFee_w, ← Nat.cast_mul, ← Nat.cast_mul]
      exact Nat.cast_lt.mpr hlt
    have hcap4 : leClass4 (Slim.box s.windL s.windL, 0) (u.endFee.D.c 4) := by
      change leClass4 (Slim.box s.windL s.windL, 0) ((u.stock.frame u.stock.self u.stock.self u.endSlab).c 4)
      rw [frame_c4]
      unfold Sound.endSlab
      split
      · exact (hz ‹_›).elim
      · exact ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, le_rfl⟩
    have hrate : Rect.cost M (Slim.box s.windL s.windL) ≤ u.endFee.rate := by
      change Rect.cost M (Slim.box s.windL s.windL) ≤ if s.dmax = 0 then 0 else (s.windK hi : ℚ) / 10000
      split
      · exact (hz ‹_›).elim
      · exact hKM
    have hvalid : Valid u.endFee.D M u.endFee.rate (Slim.box s.windL s.windL) :=
      ⟨chamber_box le_rfl, hposL, hlamM, hcap4, hrate⟩
    have hlead0 : leClass4 unitClass4 (u.windCap.c 0) := by
      rw [Sound.windCap, frame_c0]; exact u.stock.lead
    exact ⟨s.dmax, s.windL, by omega, hd_lt, by unfold Suite.windL; omega,
      harea, hlead0, u.endFee_lead, hvalid⟩

def Sound.tables (u : Sound s hi) : Tables :=
  ⟨⟨u.one,u.flat,u.col.original u.stock 0,u.shared⟩,u.thin,u.endFee,
    u.stock.frame u.stock.self u.stock.self u.stock.self⟩

lemma Sound.fourth (u : Sound s hi) (h : Holds s.p R₀) : rows R₀ u.shared.D 4 := by
  intro j f hf
  exact (h.size j f hf).mono
    ⟨⟨u.reach,u.width,Nat.div_le_div_right u.width,u.width⟩,le_rfl⟩ le_rfl

lemma Sound.ex_scale (u : Sound s hi) :
    leClass4 (scaleClass4 (s.num hi) ((u.main.original u.stock p7000).D.c 4))
      (scaleClass4 s.den (u.shared.D.c 4)) := by
  change leClass4 (scaleClass4 _ (s.surface.big,1))
    (scaleClass4 _ (Slim.box s.D s.W,s.p.a))
  simp only [scaleClass4,scaleCap4,leClass4,leCap4,Iso.big,Slim.box,mul_one]
  refine ⟨⟨u.d,u.w,?_,u.w⟩,u.a⟩
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  rw [mul_left_comm,mul_left_comm 2 s.den,←u.even]
  exact (Nat.mul_le_mul_left _ (Nat.mul_div_le s.surface.W 2)).trans u.w

def Sound.exchange (u : Sound s hi) :
    Exchange (u.main.original u.stock p7000).D u.shared.D
      (u.main.original u.stock p7000).rate u.shared.rate := by
  have hw := u.main.pos
  have he := u.fees.etap
  refine ⟨s.num hi,s.den,u.stock.lead,u.ex_scale,Nat.mul_pos (by decide) hw,u.shared.nn,?_⟩
  change (↑(10000*s.w₃:ℕ):ℚ)*(s.surface.K hi/10000:ℚ) ≤
    (↑(s.surface.K hi*s.eta):ℚ)*(s.w₃/s.eta:ℚ)
  push_cast
  field_simp
  exact le_rfl

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteBooks7054

section RectMetricRouteScale7054

set_option maxHeartbeats 1800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)

namespace Ladder

open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35579 u del} {Γ : Finset K1.K}
  {F : P1.FamilyAt 178818 M Γ} {Δ A : Finset K1.K} {γ : K1.K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

open Koala7000.StaticDiff (IsZFree zCoeff isZFree_zCoeff hasCap4_zCoeff sum_zCoeff_eq)
open Koala7000.FloorBeforeFrob (swapZVConj)
variable {p q : Poly4} {a₀ b₀ d₀ w₀ g : ℕ} {x y : Jets5} {J : Ideal Jets5}

open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
open LocalCount
namespace Route

variable {p : Panel} {h₁ u₁ w₁ n₁ s₁ : ℕ}
open Koala7014.IsolatedJet22J (lamMode1 Kcost1)
open Koala7014.CascadePair (lamMode1_mono_k Kcost1_mono_k)

variable {z : Iso} {hi : ℕ}

variable {s : Suite}

open Koala7000.StaticDiff (Cstat b7000)

lemma box3.test {V W : ℕ} (h : 6*(d*V+W) < box3 d * W) :
    d*(V:ℚ)+W < ((d+3).choose 3:ℚ)*W := by
  rw [box3.eq,mul_assoc] at h
  exact_mod_cast Nat.lt_of_mul_lt_mul_left h

lemma Sound.zone (u : Sound s hi) (hm : RangeOK M) :
    FlatRate M u.flat index s.df := by
  refine ⟨?_,u.fhi,⟨u.fpos,by decide⟩,?_,u.stock.ends _ _⟩
  · change s.df * area (u.stock.ray index 0) + weight index s.col <
      ((s.df+3).choose 3:ℚ) * weight index s.col
    rw [Stock.ray,u.stock.triple_fee]
    have hh := box3.test u.flex
    push_cast at hh
    exact hh
  change (Cstat (b7000+M.overhead.toNat):ℚ)*s.df ≤
    (542000*s.df/(2*index:ℚ))*(2*index:ℚ)
  rw [div_mul_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast constant_le hm) (Nat.cast_nonneg _)

lemma Sound.survey (u : Sound s hi) (hm : RangeOK M) :
    ScaledCeiling u.thin.D M s.dt s.thin := by
  refine ⟨⟨rfl,rfl⟩,u.tpos,u.thi,?_,?_⟩
  · change s.dt * (area (u.stock.frame u.stock.self u.stock.self (basic 1 1)) / s.thin)
        + p7000 < ((s.dt+3).choose 3:ℚ)*p7000
    rw [u.stock.quad_fee,←mul_div_assoc,div_add' _ _ _ (by exact_mod_cast u.fees.thinp.ne'),
      div_lt_iff₀ (by exact_mod_cast u.fees.thinp),mul_assoc]
    have hh := box3.test u.ample
    push_cast at hh
    exact hh
  exact_mod_cast (Nat.mul_le_mul_right s.dt (constant_le hm)).trans u.tlim

def Sound.main_metric (u : Sound s hi) (h : Holds s.p R₀) (hm : M.overhead.toNat ≤ hi) :
    SharedMetric R₀ M u.shared s.p.m s.p.e s.n2 s.p.i s.p.j :=
  ⟨u.main.original u.stock p7000,u.main.metric u.stock h hm u.base.step2 u.base.ml
      (u.wall h) u.base.fit,rfl,u.stock.tri h _ _,u.fourth h,u.exchange,point_graph⟩

end Route

end Ladder
end Rect

end
end Koala7054

end RectMetricRouteScale7054
