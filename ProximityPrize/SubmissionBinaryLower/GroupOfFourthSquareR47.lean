import ProximityPrize.SubmissionBinaryLower.GroupOfFourthShiftOrder47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthGHard47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVWidth47
import ProximityPrize.SubmissionBinaryLower.GInput47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthVDeg47

-- Source unit FourthBandsProof47.lean
section UnitOfFourthBandsProof47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Family47
variable {S : Finset K} {q : ℕ} {f:Family47 S q}

private theorem band_row (r:f.Rich) (z:K) (D:KerD45Data) (cap den mid:ℕ)
    (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1) (c:f.c z=D.gj 0)
    (ld:r.l.natDegree=D.n0+D.n1) (bn:D.gj 1≠0)
    (t:(D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤(cap:ℤ))
    (d:den≤(denominator (D.gj 2)).natDegree) (m:2097152+mid≤(D.gj 1).natDegree) :
    (f.a z).natDegree+r.l.natDegree≤ cap ∧ (f.b z).natDegree≤ cap ∧
    (f.c z).natDegree+r.l.natDegree≤4194300+cap ∧ den≤(denominator (f.a z)).natDegree ∧
    mid≤(f.b z).natDegree := by
  have ln : r.l≠0 := right_ne_zero_of_mul (show f.H*r.l≠0 by rw [r.hl];exact ndomN)
  have hn := congrArg natDegree r.hl
  rw [natDegree_mul f.hn ln,locator_degree] at hn
  have b0 : f.b z≠0 := right_ne_zero_of_mul (show f.H*f.b z≠0 by rw [b];exact bn)
  have bd := congrArg natDegree b
  rw [natDegree_mul f.hn b0] at bd
  obtain ⟨ta,tb,tc⟩ := degABC D
  have tn := D.hWF_lo
  have wy : wY=1048575 := by decide
  unfold cost at ta tb tc
  rw [wy] at ta tb tc tn
  rw [a,c]
  omega

theorem GHard47.bands (h : f.GHard47) : Nonempty (f.Bands 306000 286000 286000) := by
  obtain ⟨_,_,r,w⟩ := h
  have rows (z:K) (hz:z∈S) :
      (f.a z).natDegree+r.l.natDegree≤306000 ∧ (f.b z).natDegree≤306000 ∧
      (f.c z).natDegree+r.l.natDegree≤4194300+306000 ∧
      286000≤(denominator (f.a z)).natDegree ∧ 286000≤(f.b z).natDegree := by
    obtain ⟨D,s,input,a,b,c,_,ld,_⟩ := w z hz
    obtain ⟨cap,_,_,wide⟩ := input.bound
    exact band_row r z D _ _ _ a b c ld input.nonzero cap wide input.middle
  exact ⟨⟨r,fun z hz=>(rows z hz).1,fun z hz=>(rows z hz).2.1,fun z hz=>(rows z hz).2.2.1,
     fun z hz=>(rows z hz).2.2.2.1,fun z hz=>(rows z hz).2.2.2.2,by omega⟩⟩

theorem AbHard47.bands (h : f.AbHard47) (hs:S.Nonempty) :
    Nonempty (f.Bands 300560 296000 185000) := by
  obtain ⟨_,_,r,w⟩ := h
  have rows (z:K) (hz:z∈S) :
      (f.a z).natDegree+r.l.natDegree≤300560 ∧ (f.b z).natDegree≤300560 ∧
      (f.c z).natDegree+r.l.natDegree≤4194300+300560 ∧
      296000≤(denominator (f.a z)).natDegree ∧ 185000≤(f.b z).natDegree := by
    obtain ⟨D,s,input,a,b,c,_,ld,_⟩ := w z hz
    obtain ⟨cap,_,_,wide⟩ := input.narrow
    obtain ⟨x,flat,bad,_,_,bn,small⟩ := input
    have unpaid : ¬FourthRow47 D := by
      intro paid
      apply bad
      unfold CrossObjective6430
      right;right;right;right;right;right;right;right
      exact paid
    exact band_row r z D _ _ _ a b c ld bn cap wide (x.ab_middle47 flat unpaid small)
  refine ⟨⟨r,fun z hz=>(rows z hz).1,fun z hz=>(rows z hz).2.1,fun z hz=>(rows z hz).2.2.1,
     fun z hz=>(rows z hz).2.2.2.1,fun z hz=>(rows z hz).2.2.2.2,?_⟩⟩
  obtain ⟨z,hz⟩ := hs
  obtain ⟨_,_,input,_,_,_,_,ld,_⟩ := w z hz
  intro _
  rw [ld]
  exact input.narrow.2.1
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthBandsProof47

-- Source unit FourthVDone47.lean
section UnitOfFourthVDone47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}


attribute [local irreducible] Ndom
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S : Finset K} {q : ℕ} (f : Family47 S q)
theorem lower47 (hq:q=1∨q=2) (hs : 100000001≤ S.card) (dep:f.Dependent)
    (hard:f.Hard) (wide:f.Wider) (choice:f.GHard47 ∨ f.AbHard47) :
    ∃ U:Finset K,∃sub:U⊆S,100000000≤ U.card ∧ (f.restrict sub).Hard ∧
        (f.restrict sub).Wider ∧ ((f.restrict sub).GHard47 ∨ (f.restrict sub).AbHard47) ∧
        (f.restrict sub).Linear := by
  rcases f.to_linear hq hs dep with aa|⟨U,sub,big,lin⟩
  · obtain ⟨a⟩ := aa
    exfalso
    rcases choice with g|ab
    · obtain ⟨p⟩ := g.bands
      exact a.impossible p hq (by omega) wide (Or.inr ⟨rfl,rfl,rfl⟩)
    obtain ⟨p⟩ := ab.bands (Finset.card_pos.mp (by omega))
    exact a.impossible p hq (by omega) wide (Or.inl ⟨rfl,rfl,rfl⟩)
  · refine ⟨U,sub,big,hard.restrict sub,wide.restrict sub,?_,lin⟩
    exact choice.imp (fun g => g.restrict sub) (fun ab => ab.restrict sub)
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthVDone47

-- Source unit FourthReduction47.lean
section UnitOfFourthReduction47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000

local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀

namespace Family47
variable {S : Finset K} {q : ℕ} {f : Family47 S q}

theorem Linear.dependent47 (h : f.Linear) (hb:∀z∈S,f.b z≠0) (hn:S.Nonempty) :
    f.Dependent := by
  obtain ⟨U,V,R,rn,e⟩:=h
  refine ⟨U^2,V^2,R*U,R*V,?_,?_⟩
  · obtain ⟨z,hz⟩:=hn
    by_cases u:U=0
    · have v:V≠0 := by
        intro vz
        have b:=e z hz
        rw [u,vz,mul_zero,zero_add,mul_zero] at b
        exact (mul_ne_zero (hb z hz) rn) b.symm
      exact Or.inr (Or.inl (pow_ne_zero _ v))
    · exact Or.inl (pow_ne_zero _ u)
  · intro z hz
    rw [show U^2+C (z^q)^4*V^2=(U+C (z^q)^2*V)^2 by
          rw [add_pow_char _ _ 2,mul_pow,←pow_mul],
        pow_two (U+C (z^q)^2*V),←mul_assoc,e z hz]
    ring

variable (f)
theorem spanReduce47 (hard : f.Hard) (hq : q=1∨q=2) (hs : 10000000000≤ S.card)
    (flat:∀s:f.Span47,(∀i,s.T i=0) →
      ∃U : Finset K,∃sub:U⊆S,100000000≤ U.card ∧ (f.restrict sub).Dependent) :
    ∃U : Finset K,∃sub:U⊆S,100000000≤ U.card ∧ (f.restrict sub).Dependent := by
  by_cases dep:f.Dependent
  · exact ⟨S,Finset.Subset.rfl,by omega,dep⟩
  obtain ⟨s⟩:=f.span47 dep
  by_cases h:∀i,s.T i=0
  · exact flat s h
  push Not at h
  obtain ⟨i,n⟩:=h
  obtain ⟨U,sub,sz,lin⟩:=s.linear_restrict hq (by omega) i n
  obtain ⟨_,_,_,rows⟩:=hard
  exact ⟨U,sub,by omega,lin.dependent47 (fun z hz=>(rows z (sub hz)).1)
    (Finset.card_pos.mp (by omega))⟩

end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthReduction47

-- Source unit FourthGVolume47.lean
section UnitOfFourthGVolume47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

set_option maxHeartbeats 42000000

theorem g_volume47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) : 2*x 14 + 3*(x 15 - 2*x 19) + 2*x 4 + 2*x 5 ≤ 52000 := by
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · cases ar <;> linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    cases ar <;> linarith

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGVolume47

-- Source unit FourthGVariation47.lean
section UnitOfFourthGVariation47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

set_option maxHeartbeats 42000000

theorem g_variation47 {x : ℕ → ℚ} {z : ℚ} (row : DegreeRows x)
    (hz : z ≤ x 8)
    (short39 : 1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6)
    (tight42 : 1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6)
    (ri : wall1RowI x) (cor : wall1Correction x) (le : lossE x)
    (ar : Grows45 (x 14) ((x 18 - x 19) / 2) (x 10) (x 17 + x 15 - x 19) (x 15 - 2 * x 19)
      (x 4 + x 5) (x 5) (x 6))
    (cheap : evenObjective47 x z < 277188) : 2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5)<0 := by
  have b1 := g_bound47 row hz short39 tight42 ri cor le ar
  have b2 := g_wide47 row hz short39 tight42 ri cor le ar cheap
  unfold evenObjective47 at cheap
  have disj := cut_disjunction row
  obtain ⟨n0, n1, n3, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, odd, _, _, _, s⟩ := row
  unfold terminalSmall.Predicate0 at n0
  unfold terminalSmall.Predicate1 at n1
  unfold terminalSmall.Predicate2 at n3
  unfold terminalSmall.Predicate8 at p8
  unfold terminalSmall.Predicate9 at p9
  unfold terminalSmall.Predicate10 at p10
  unfold terminalSmall.Predicate11 at p11
  unfold terminalSmall.Predicate12 at p12
  unfold terminalSmall.Predicate13 at p13
  unfold terminalSmall.Predicate14 at p14
  unfold terminalSmall.Predicate15 at p15
  unfold terminalSmall.Predicate16 at p16
  unfold terminalSmall.Predicate17 at p17
  unfold sRow qDegree at s
  have r : 524288+4*x 6-x 14-x 10-3*(x 4+x 5) ≤ 0 := by linarith only [s, p14, n1]
  have hzt : z ≤ x 1 := hz.trans p9
  unfold wall1RowI qDegree uDegree yDegree at ri
  unfold wall1Correction qDegree uDegree yDegree at cor
  unfold lossE at le
  rcases disj with cc | ⟨c, p, bb⟩
  · linarith
  · unfold terminalSmall.Predicate33 at c
    unfold terminalSmall.Predicate35 at p
    linarith

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGVariation47

-- Source unit FourthGRecord47.lean
section UnitOfFourthGRecord47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

open B6407ScaledShearPullback (denominator)

noncomputable def gterm47 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) : ℤ :=
     4*spatialDegree (ext A.terminalK)+4*(2*spatialDegree (ext (A.terminalD B))+
       spatialDegree (ext (A.terminalY B)))+spatialDegree (ext R)-
       5*spatialDegree (ext (planeMap (A.secondG B)))+
       4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))

structure GRecord47 {D : KerD45Data} (s : KerD45Syzygy D) where
  p : K[X]
  q : K[X]
  r : K[X]
  R : E
  T : E
  A : NativeAlphaData s p q R T
  B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q
  input : NativeInputs A r
  data : A.TerminalData B r
  variation : gterm47 A B<0
  volume : 2*spatialDegree R+3*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+
    2*(D.n0:ℤ)+2*(D.n1:ℤ) ≤ 52000

theorem grecord47 (unpaid : GInput47 s) : Nonempty (GRecord47 s) := by
  obtain ⟨p,q,r,R,T,A,B,input,On,gate,short39,tight42,bad⟩:=unpaid
  by_cases zero : A.secondPhi B = 0
  swap
  · exfalso
    apply bad
    have hComp := native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
      On R T input.Tn input.norm A B zero input.width gate short39 input.cap input.primitive
    unfold CrossObjective6430
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))) hComp

  have no : ¬ terminalPrices (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) := by
    intro obj
    apply bad
    unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
    simp only [terminalCoordinates] at obj
    unfold CrossObjective6430
    rcases obj with h₁ | h₂ | h₃
    · left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₁ ⊢
      linarith only [h₁]
    · right; left
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₂ ⊢
      linarith only [h₂]
    · right; right; right; right; right; right; right; right
      apply (Int.cast_le (R:=ℚ)).mp
      push_cast at h₃ ⊢
      linarith only [h₃]

  obtain ⟨ri,cor,le,proof⟩ := (terminal_leading_reduction47 input zero short39 tight42).resolve_left no
  have cheap : evenObjective47 (terminalCoordinates A B r)
      ((denominator (D.gj 2)).natDegree : ℚ) < 277188 :=
    lt_of_not_ge (fun g => no (Or.inr (Or.inr g)))
  obtain ⟨data⟩ := A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
    input.Tn zero input.norm input.width
  have rows := native_degree_rows data input
  have hz := reduced_leading_coordinate (A := A) (B := B) (r := r)
  have hshort : let x := terminalCoordinates A B r
                1000*x 1+1310*(2*x 4+x 5) ≤ 299825000+1195*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr short39
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c
  have htight : let x := terminalCoordinates A B r
                1000*x 1+1317*(x 4+x 5) ≤ 301000000+1142*x 6 := by
    have c := Int.cast_le (R:=ℚ).mpr tight42
    simp only [terminalCoordinates]
    push_cast at c ⊢
    exact c

  have var := g_variation47 rows hz hshort htight ri cor le proof cheap
  have vol := g_volume47 rows hz hshort htight ri cor le proof cheap
  have cu := u_coordinate (A:=A) (B:=B) (r:=r)
  have cy := source_coordinate (A:=A) (B:=B) (r:=r)
  unfold uDegree yDegree at cu
  unfold yDegree at cy
  rw [← cu,← denominator_coordinate (A:=A) (B:=B) (r:=r),← cy] at var
  rw [← cy] at vol
  obtain ⟨hg,hk,hy,hr,hd⟩ := wall1_global_degrees data input.bn input.qn input.q2 input.width
  refine ⟨⟨p,q,r,R,T,A,B,input,data,?_,?_⟩⟩
  · have t : 2*spatialDegree (nativeDeterminantValue p q r)+
        4*(spatialDegree A.P+spatialDegree B.next+((alphaY (C A.eta) B.num B.den).natDegree:ℤ))+
        spatialDegree R-5*(524288+(B.den.natDegree:ℤ))+4*(B.den.natDegree:ℤ)+
        10*((D.n0:ℤ)+(D.n1:ℤ))<0 := by
      apply (Int.cast_lt (R:=ℚ)).mp
      simp only [terminalCoordinates] at var
      push_cast at var ⊢
      exact var
    unfold gterm47
    linarith only [t,hg,hk,hy,hr,hd]
  · apply (Int.cast_le (R:=ℚ)).mp
    simp only [terminalCoordinates] at vol
    push_cast at vol ⊢
    exact vol

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGRecord47

-- Source unit FourthGDensity47.lean
section UnitOfFourthGDensity47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def den47 (a b G e : K[X]) :=
    e^4*(a*b).derivative*Ndom^2+G^4*(a*b*Ndom).derivative
noncomputable def qden47 (a b G e t : K[X]) := den47 a b G e^2*t^4
noncomputable def qnum47 (a b G e H t m : K[X]) :=
    e^4*((C (Ndom.coeff 1))^2*a^4*G^8*H^4*m^4+
        (a*b).derivative*den47 a b G e*Ndom^2*t^4)
noncomputable def j47 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) :=
    A.layer.next*(A.terminalCross B)^2

theorem j_ne47 (data : A.TerminalData B r) : j47 A B≠0 :=
  mul_ne_zero A.layer.next_ne (pow_ne_zero _ data.terminalCross_ne)

theorem j_square47 (data : A.TerminalData B r) :
    (j47 A B)^2=(planeMap B.den)^4*(planeMap q)^2+
      (planeMap (A.secondG B))^4*(rationalOdd (nativeBetaCoefficient D))^2 := by
  have qeq : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
  conv_rhs =>
    lhs
    rhs
    arg 1
    rw [qeq]
  have oe : rationalOdd (nativeBetaCoefficient D)=A.layer.next*(planeMap A.layer.den)^2 := A.layer.odd_eq
  rw [j47,data.cross_eq,oe,add_pow_char _ _ 2]
  rw [mul_pow A.layer.next,add_pow_char _ _ 2]
  ring

theorem j_product47 (data : A.TerminalData B r) (input : NativeInputs A r) :
    planeMap (den47 (D.gj 2) (D.gj 1) (A.secondG B) B.den)=
      (planeMap Ndom)^2*(j47 A B)^2 := by
  have n : planeMap Ndom≠0 := plane_ne (by intro h;have d := B6407ExteriorNative.locator_degree;rw [h,natDegree_zero] at d;omega)
  have h : (rationalOdd (nativeBetaCoefficient D))^2 =
      planeMap ((D.gj 2*D.gj 1)*Ndom).derivative/(planeMap Ndom)^2 := by
    change rationalDerivative (planeMap (D.gj 2*D.gj 1)/planeMap Ndom)=_
    rw [rationalDerivative_div _ _ n,rationalDerivative_algebraMap,
      rationalDerivative_algebraMap,derivative_mul (g:=Ndom)]
    simp only [map_add,map_mul (planeMap)]
  rw [j_square47 data,h,den47,←input.q2]
  simp only [map_add,map_mul,map_pow]
  field_simp
  <;> ring

theorem k_square47 (data : A.TerminalData B r) :
    A.terminalK^2=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*
      (planeMap (A.secondG B))^4*data.direction^4 + planeMap q*j47 A B*data.direction^2 := by
  have qeq : planeMap q=A.layer.next*(planeMap A.G)^2 := A.layer.wronskian
  have gam : planeMap (C (Ndom.coeff 1))=planeMap (C A.gamma)^4 := by
    rw [←map_pow,←C_pow,A.gamma_eq]
  conv_rhs =>
    rhs
    lhs
    lhs
    rw [qeq]
  rw [data.K_eq,add_pow_char _ _ 2,gam,j47]
  ring

theorem rho_native47 (data : A.TerminalData B r) :
    rho data=ext (planeMap B.den*A.terminalK/(j47 A B*data.direction)) := by
  have fact : A.terminalD B ^2*A.terminalY B=j47 A B := by
    rw [j47,NativeAlphaData.terminalD,NativeAlphaData.terminalY,mul_pow,
        mul_right_comm,←B.factor]
  have e : planeMap B.den*(A.terminalD B*A.terminalV B)^4/
       (A.terminalV B*data.S*A.terminalY B)=planeMap B.den*A.terminalK/(j47 A B*data.direction) := by
    rw [←fact,NativeAlphaData.terminalV,NativeAlphaData.TerminalData.S,data.det]
    field_simp [data.den_ne,data.root_ne,data.direction_ne,A.terminalY_ne B]
  rw [←e]
  simp only [rho,map_mul,map_pow,map_div₀]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGDensity47

-- Source unit FourthGWeights47.lean
section UnitOfFourthGWeights47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem g_weigh (e G P m M H l t a b d k j q F : E)
    (jn : j≠0) (dn : d≠0)
    (hl : H*l=M) (pm : P*m=t*l*d)
    (kd : k^2=b*a^2*G^4*d^4+q*j*d^2)
    (fd : F=P^4*(M^2*j^2)) :
    (e*P)^4*(b^2*a^4*(G*P)^8*H^4*m^4+q^2*F*M^2*t^4)=
      (e*k/(j*d))^4*(F^2*t^4) := by
  have k4 : k^4=b^2*a^4*G^8*d^8+q^2*j^2*d^4 := by
    rw [show k^4=(k^2)^2 by ring,kd,add_pow_char _ _ 2];ring
  have pm4 := congrArg (fun x : E => x^4) pm
  rw [fd,←hl,div_pow,mul_pow e k,k4]
  field_simp [jn,dn]
  linear_combination e^4*P^8*H^4*b^2*a^4*G^8*pm4

theorem den47_scale (a b G e P : K[X]) :
    den47 a b (G*P) (e*P)=P^4*den47 a b G e := by
  unfold den47
  ring

theorem qnum47_weight (data : A.TerminalData B r) (input : NativeInputs A r)
    {G e H l t m P : K[X]} (pn : P≠0)
    (g : G=A.secondG B*P) (e0 : e=B.den*P)
    (hl : H*l=Ndom) (tn : t≠0)
    (pm : planeMap (P*m)=planeMap (t*l)*data.direction) :
    qden47 (D.gj 2) (D.gj 1) G e t≠0 ∧
      ext (planeMap (qnum47 (D.gj 2) (D.gj 1) G e H t m))=
        (rho data)^4*ext (planeMap (qden47 (D.gj 2) (D.gj 1) G e t)) := by
  have dn : Ndom≠0 := by
    intro h
    have d := B6407ExteriorNative.locator_degree
    rw [h,natDegree_zero] at d
    omega
  have jn := j_ne47 data
  have h : planeMap H*planeMap l=planeMap Ndom := by rw [←map_mul,hl]
  have fd : planeMap (den47 (D.gj 2) (D.gj 1) G e)=
      planeMap P^4*(planeMap Ndom^2*j47 A B^2) := by
    rw [g,e0,den47_scale,map_mul,map_pow,j_product47 data input]
  constructor
  · have an : planeMap (den47 (D.gj 2) (D.gj 1) G e)≠0 := by
      rw [fd]
      exact mul_ne_zero (pow_ne_zero _ (plane_ne pn))
        (mul_ne_zero (pow_ne_zero _ (plane_ne dn)) (pow_ne_zero _ jn))
    have nt : den47 (D.gj 2) (D.gj 1) G e≠0 := by intro n;exact an (by rw [n,map_zero])
    exact mul_ne_zero (pow_ne_zero 2 nt) (pow_ne_zero 4 tn)
  · rw [rho_native47,←map_pow,←map_mul]
    apply congrArg ext
    rw [map_mul,map_mul] at pm
    have u := g_weigh (planeMap B.den) _ _ _ _ _ _ _ _ _ _ _ _ _ _ jn data.direction_ne h pm
      (k_square47 data) fd
    rw [qnum47,qden47,←input.q2]
    simp only [map_mul,map_add,map_pow]
    rw [←map_mul planeMap B.den P,←e0,←map_mul planeMap (A.secondG B) P,←g] at u
    exact u

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGWeights47

-- Source unit FourthGLocal47.lean
section UnitOfFourthGLocal47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem g_local_zero {k u w i : ℤ} (ui : 0 ≤ i) (ku : -i ≤ k) (un : 0 ≤ u)
    (wu : w ≤ u+i) (neg : w<0 → -w ≤ k) :
    4*|k-u+w| ≤ 4*k+4*u-w+10*i := by
  by_cases z : 0 ≤ k-u+w
  · rw [abs_of_nonneg z];omega
  rw [abs_of_nonpos (le_of_not_ge z)]
  omega

theorem g_local_pos {k u w i g h : ℤ}
    (ui : 0 ≤ i) (ku : -i ≤ k) (un : 0 ≤ u)
    (wu : w ≤ 2*u+i) (so : w-3*i ≤ 2*k)
    (mn : min (4*(2*g-w-u)) (4*g-2*(u+i))  ≤  4*h)
    (eq : 0< h → k=u-w) :
    0 ≤ 4*k+4*u-w-4*g+10*i+4*max 0 h := by
  omega

theorem g_local_w {kind : TerminalSiteKind} {n : TerminalPointNumbers}
    (pr : TerminalPointRows kind n) (gp : 0< n.secondNumerator)
    (rn : 0≤2*n.terminalDenominator+n.finalSource) :
    n.secondNumerator-n.firstDirection≤2*(2*n.terminalDenominator+n.finalSource)+kind.lowAllowance := by
  have ip : 0≤ kind.lowAllowance := by cases kind <;> decide
  by_cases hc : n.crossPolynomial< n.secondNumerator
  · have eq := (wall1_caseB_lt pr gp hc).2.1
    have cap := pr.effective_pole_cap
    have sh := pr.shift_cap
    have loss := pr.loss
    have phi := pr.phi_eq
    have co := pr.second_factor
    have d := pr.D_eq
    omega
  · have e := (wall1_caseB_ge pr gp (le_of_not_gt hc)).2.2
    omega

theorem g_local_error (data : A.TerminalData B r) (x : L)
    {kind : TerminalSiteKind} {m : ℤ} (pr : TerminalPointRows kind (data.pointNumbers x m))
    (hz : (data.pointNumbers x m).secondDenominator=0)
    (h1 : rho data+1 ≠ 0) :
    let n := data.pointNumbers x m
    min (4*(2*n.secondNumerator-(n.secondNumerator-n.firstDirection)-
      (2*n.terminalDenominator+n.finalSource)))
      (4*n.secondNumerator-2*(2*n.terminalDenominator+n.finalSource+kind.lowAllowance))
      ≤4*ord x (rho data+1) := by
  let n := data.pointNumbers x m
  have ea : ext (rhoErrorA data) ≠ 0 := extend_ne
    (div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (plane_ne B.den_ne)
      (mul_ne_zero (pow_ne_zero _ (plane_ne (C_ne_zero.mpr A.gamma_ne))) (plane_ne D.g2_ne_zero)))
      (pow_ne_zero _ data.terminalZ_ne)) data.S_ne)
      (mul_ne_zero (pow_ne_zero _ data.terminalV_ne) (A.terminalY_ne B)))
  have eb : ext (rhoErrorB A B) ≠ 0 := extend_ne
    (div_ne_zero (mul_ne_zero (plane_ne data.secondG_ne) (plane_ne A.layer.den_ne)) data.terminalCross_ne)
  have es : ext (rhoErrorA data)+ext (rhoErrorB A B) ≠ 0 := by
    rw [← rho_add_one data]
    exact h1
  have hm := min_le_ord_add x ea eb es
  rw [← rho_add_one data] at hm
  have ⟨oa, ob⟩ := rho_error_orders data x
  change ord x (ext (rhoErrorA data)) = n.secondDenominator+n.leading+
    2*(n.secondNumerator-3*n.terminalDenominator)+n.resultantDirection-2*n.terminalVOrder-n.finalSource at oa
  change ord x (ext (rhoErrorB A B)) = n.secondNumerator+n.firstDenominator-n.crossPolynomial at ob
  have oa' : ord x (ext (rhoErrorA data)) = n.leading+2*n.secondNumerator-
      (n.secondNumerator-n.firstDirection)-(2*n.terminalDenominator+n.finalSource) := by
    linarith only [oa, hz, pr.V_eq, pr.S_eq, pr.det_eq]
  rw [oa', ob] at hm
  change TerminalPointRows kind n at pr
  have l := pr.leading_nonneg
  have d := pr.first_denominator_nonneg
  have e := pr.D_eq
  have c := pr.source_lower
  have f := pr.second_factor
  dsimp only
  unfold n at *
  omega

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGLocal47

-- Source unit FourthGCharge47.lean
section UnitOfFourthGCharge47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def fee47 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q) (x : L) : ℤ :=
     4*ord x (ext A.terminalK)+4*(2*ord x (ext (A.terminalD B))+
       ord x (ext (A.terminalY B)))+ord x (ext R)-
       5*ord x (ext (planeMap (A.secondG B)))+
       4*ord x (ext (planeMap B.den))+10*squarePolarAllowance D x

theorem g_cost_away (data : A.TerminalData B r) (input : NativeInputs A r) (x : L)
    (zero : ord x (ext (planeMap (A.secondG B)))=0) :
    |ord x ((rho data)^4)| ≤ fee47 A B x := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
  obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_, ai, _⟩ := atSite.site_values
  let n := data.pointNumbers x m
  change TerminalPointRows kind n at pr
  change n.secondNumerator=0 at zero
  have si := arithmetic_site data input atSite pr
  obtain ⟨_,_,_,wu,neg,_⟩ := wall1_caseA_bounds pr zero
  have bound := g_local_zero si.ii si.k si.rn wu neg
  have zd := pr.second_denominator_nonneg
  have o := rho_order data x m pr
  dsimp only at o
  rw [ord_pow x (rho_ne data),o,fee47,ai]
  change |((4:ℕ):ℤ)*(n.secondDenominator+n.determinantRoot-
    (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))| ≤
    4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
      5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance
  rw [abs_le]
  have ba := abs_le.mp (show |n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
       (n.secondNumerator-n.firstDirection)| ≤
        (4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)-
        (n.secondNumerator-n.firstDirection)+10*kind.lowAllowance)/4 from
        by apply (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<4)).mpr;rw [mul_comm];exact bound)
  omega

theorem g_cost_inside (data : A.TerminalData B r) (input : NativeInputs A r) (x : L)
    (nz : ord x (ext (planeMap (A.secondG B)))≠0)
    (sn : (rho data)^4+1≠0) :
    0 ≤ fee47 A B x + max 0 (ord x ((rho data)^4+1)) := by
  obtain ⟨kind, atSite⟩ := exists_terminalSiteAt D input.cap x
  obtain ⟨m, pr⟩ := data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_, ai, _⟩ := atSite.site_values
  let n := data.pointNumbers x m
  change TerminalPointRows kind n at pr
  change n.secondNumerator≠0 at nz
  have si := arithmetic_site data input atSite pr
  have gp := lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm nz)
  have sw := g_local_w pr gp si.rn
  have pw : (rho data)^4+1=(rho data+1)^4 := by
    rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,one_pow]
  have h1 : rho data+1≠0 := by
    intro e
    exact sn (by rw [pw,e,zero_pow (by decide : 4≠0)])
  have hz : n.secondDenominator=0 := pr.coprime_second.resolve_left nz
  have mn := g_local_error data x pr hz h1
  have so := si.so
  have vn := si.vn
  have bn := si.bn
  have bound := g_local_pos si.ii si.k si.rn sw
    (by linarith only [so,vn,bn]) mn
  have hunit (h : 0< ord x (rho data+1)) : ord x (rho data)=0 := by
    have e : (1:EL)+(rho data+1)=rho data := by
      rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have eq := ord_add_of_lt x (one_ne_zero : (1:EL)≠0) h1 (by simpa only [ord_one] using h)
    rw [e,ord_one] at eq
    exact eq.2
  have o := rho_order data x m pr
  change ord x (rho data)=n.secondDenominator+n.determinantRoot-
    (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at o
  specialize bound (by intro h;have := hunit h;unfold n at *;omega)
  rw [fee47,ai,pw,ord_pow x h1]
  change 0 ≤ 4*n.determinantRoot+4*(2*n.terminalDenominator+n.finalSource)+n.firstDirection-
      5*n.secondNumerator+4*n.secondDenominator+10*kind.lowAllowance+
        max 0 (((4:ℕ):ℤ)*ord x (rho data+1))
  unfold n at *
  omega

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGCharge47

-- Source unit FourthGScore47.lean
section UnitOfFourthGScore47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

noncomputable def score47 (G : K[X]) (P : EL) (x : L) : ℤ :=
    if ord x (ext (planeMap G))=0 then -|ord x P| else max 0 (ord x (P+1))

def Profit47 (G : K[X]) (P : EL) : Prop :=
  P≠0 ∧ (P+1≠0 → ∃ A : Finset L, ∀ S : Finset L, A⊆S → 0 < ∑ x∈S,score47 G P x)

theorem g_score47 (data : A.TerminalData B r) (input : NativeInputs A r)
    (var : gterm47 A B<0) :
    Profit47 (A.secondG B) ((rho data)^4) := by
  refine ⟨pow_ne_zero _ (rho_ne data),?_⟩
  intro sn
  let g := ext (planeMap (A.secondG B))
  let rv := ext R
  let k := ext A.terminalK
  let d := ext (A.terminalD B)
  let y := ext (A.terminalY B)
  let e := ext (planeMap B.den)
  let U := (terminalSupport g ∪ terminalSupport rv) ∪
    (terminalSupport k ∪ terminalSupport d) ∪ (terminalSupport y ∪ terminalSupport e)
  refine ⟨U,?_⟩
  intro S hs
  have sg : terminalSupport g ⊆ S := Finset.Subset.trans (by intro x hx;simp [U,hx]) hs
  have sr : terminalSupport rv ⊆ S := Finset.Subset.trans (by intro x hx;simp [U,hx]) hs
  have sk : terminalSupport k ⊆ S := Finset.Subset.trans (by intro x hx;simp [U,hx]) hs
  have sd : terminalSupport d ⊆ S := Finset.Subset.trans (by intro x hx;simp [U,hx]) hs
  have sy : terminalSupport y ⊆ S := Finset.Subset.trans (by intro x hx;simp [U,hx]) hs
  have se : terminalSupport e ⊆ S := Finset.Subset.trans (by intro x hx;simp [U,hx]) hs
  have point (x : L) (_ : x∈S) :
      0 ≤ fee47 A B x + score47 (A.secondG B) ((rho data)^4) x := by
    unfold score47
    split
    · rename_i h
      exact sub_nonneg.mpr (g_cost_away data input x h)
    · rename_i h
      exact g_cost_inside data input x h sn
  have sm := Finset.sum_le_sum point
  have av := sum_allowance_le D S
  have ed : spatialDegree e = (B.den.natDegree:ℤ) := by
    rw [show e=ext (planeMap B.den) from rfl,spatialDegree_extend _ _ (plane_ne B.den_ne),
      spatialDegree_algebraMap]
  change ∑ _x∈S,(0:ℤ) ≤ ∑ x∈S,(4*ord x k+4*(2*ord x d+ord x y)+ord x rv-
      5*ord x g+4*ord x e+10*squarePolarAllowance D x+
      score47 (A.secondG B) ((rho data)^4) x) at sm
  simp only [Finset.sum_const_zero, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum,
      terminal_sum_degree g S sg, terminal_sum_degree rv S sr, terminal_sum_degree k S sk,
      terminal_sum_degree d S sd, terminal_sum_degree y S sy, terminal_sum_degree e S se] at sm
  change 4*spatialDegree k+4*(2*spatialDegree d+spatialDegree y)+spatialDegree rv-
       5*spatialDegree g+4*(B.den.natDegree:ℤ)+10*((D.n0:ℤ)+(D.n1:ℤ))<0 at var
  push_cast at av
  linarith only [sm,ed,var,av]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGScore47

-- Source unit FourthGEqual47.lean
section UnitOfFourthGEqual47
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators

set_option autoImplicit false
attribute [local irreducible] Ndom
set_option maxHeartbeats 2100000
set_option maxRecDepth 5500

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

private theorem g_compare (G : K[X]) (P Q : EL) (pn : P≠0) (qn : Q≠0)
    (ps : P+1≠0) (qs : Q+1≠0) (n : P+Q≠0) (x : L)
    (same : ord x (ext (planeMap G))≠0 →
       ord x P=ord x Q ∧ ord x (P+1)=ord x (Q+1)) :
    score47 G P x+score47 G Q x ≤ 2*ord x (P+Q)-ord x P-ord x Q := by
  have t := min_le_ord_add x pn qn n
  unfold score47
  by_cases z : ord x (ext (planeMap G))=0
  · rw [ite_eq_left z,ite_eq_left z]
    have a := neg_abs_le (ord x P)
    have b := neg_abs_le (ord x Q)
    have c := le_abs_self (ord x P)
    have d := le_abs_self (ord x Q)
    omega
  rw [ite_eq_right z,ite_eq_right z]
  obtain ⟨pq,pq1⟩ := same z
  have eq : P+1+(Q+1)=P+Q := by rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  have s := min_le_ord_add x ps qs (show P+1+(Q+1)≠0 by rw [eq];exact n)
  rw [eq] at s
  by_cases v : 0< ord x (P+1)
  · have e : (1:EL)+(P+1)=P := by
      rw [add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    have g := ord_add_of_lt x (one_ne_zero : (1:EL)≠0) ps (by simpa only [ord_one] using v)
    rw [e,ord_one] at g
    omega
  omega

theorem g_equal47 {G : K[X]} {P Q : EL} (p : Profit47 G P) (q : Profit47 G Q)
    (d : spatialDegree P=spatialDegree Q)
    (m : P+1=0 ↔ Q+1=0)
    (same : ∀x : L, ord x (ext (planeMap G))≠0 →
       ord x P=ord x Q ∧ ord x (P+1)=ord x (Q+1)) :
    P=Q := by
  by_cases ps : P+1=0
  · exact add_right_cancel (ps.trans (m.mp ps).symm)
  have qs : Q+1≠0 := mt m.mpr ps
  by_contra neq
  have n : P+Q≠0 := fun h => neq ((eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _))
  obtain ⟨A,pa⟩ := p.2 ps
  obtain ⟨B,pb⟩ := q.2 qs
  let S := A ∪ B ∪ (terminalSupport P ∪ terminalSupport Q ∪ terminalSupport (P+Q))
  have p1 := pa S (by intro x hx;simp [S,hx])
  have p2 := pb S (by intro x hx;simp [S,hx])
  have sp : terminalSupport P ⊆ S := by intro x hx;simp [S,hx]
  have sq : terminalSupport Q ⊆ S := by intro x hx;simp [S,hx]
  have sr : terminalSupport (P+Q) ⊆ S := by intro x hx;simp [S,hx]
  have bound := Finset.sum_le_sum (s:=S) (fun x _ => g_compare G P Q p.1 q.1 ps qs n x (same x))
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      ←Finset.mul_sum,terminal_sum_degree P S sp,terminal_sum_degree Q S sq,
      terminal_sum_degree (P+Q) S sr] at bound
  have low := spatialDegree_add_le n
  omega

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfFourthGEqual47

-- Source unit FourthSquareSpan47.lean
section UnitOfFourthSquareSpan47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

structure Square where
  t : K[X]
  dn : s.D=t^2
  h : Fin 2 → K[X]
  flat : ∀ i, s.u i=(h i)^2
  κ : K[X]
  kd : κ.natDegree≤0
  mh : hasseDeriv 2 Ndom=κ*Ndom.derivative

theorem square_of_flat (t : K[X]) (de : s.D=t^2) (flat : ∀i,s.T i=0) :
    Nonempty s.Square := by
  obtain ⟨κ,kd,mh⟩ := locator_operator_coefficient
  have sq (i : Fin 2) : ∃h : K[X], s.u i=h^2 := by
    apply (derivative_eq_zero_iff_sq _).mp
    have e := flat i
    rw [T,de,derivative_mul,derivative_square,zero_mul,zero_add] at e
    exact (mul_eq_zero.mp e).resolve_left (de ▸ s.dn)
  choose h hh using sq
  exact ⟨⟨t,de,h,hh,κ,kd,mh⟩⟩

namespace Square
variable {s} (g : s.Square)
def hz (z : K) := part g.h (C (z^q))
def nz (z : K) := g.t*f.msg z+f.H*g.hz z
theorem tn : g.t≠0 := by
  intro h
  exact s.dn (by rw [g.dn,h,zero_pow (by decide : 2≠0)])
theorem td : g.t.natDegree≤612000 := by
  have b := s.dd
  rw [g.dn,natDegree_pow] at b
  omega
theorem uz_sq (z : K) : s.uz z=(g.hz z)^2 := by
  rw [uz,hz,part,part,g.flat,g.flat,zc47,add_pow_char _ _ 2,mul_pow]
theorem nz_sq (z : K) : part s.U (C (z^q)^2)=(g.nz z)^2 := by
  rw [s.u_part,g.dn,show part s.u (C (z^q)^2)=(g.hz z)^2 from g.uz_sq z,
    nz,add_pow_char (g.t*f.msg z) (f.H*g.hz z) 2,mul_pow,mul_pow,msg]
theorem nd (z : K) : (g.nz z).natDegree≤1664500 := by
  have b := part_deg s.ud (z^q) 2
  rw [g.nz_sq,natDegree_pow] at b
  omega
theorem wz_formula (z : K) :
    s.wz z=f.H*(g.hz z)^4+g.t^2*s.vz z := by
  rw [s.wz_eq,g.uz_sq,g.dn,←pow_mul]
theorem wz_main (z : K) :
    f.H^3*s.wz z=(g.nz z)^4+g.t^2*part s.V (C (z^q)^4) := by
  rw [show (g.nz z)^4=((g.nz z)^2)^2 by ring,←g.nz_sq,←g.dn]
  rw [wz,part,part,part,zc47,add_pow_char _ _ 2,mul_pow,←pow_mul]
  linear_combination s.W_eq 0 + C (z^q)^4*s.W_eq 1
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquareSpan47

-- Source unit FourthSquareR47.lean
section UnitOfFourthSquareR47
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
set_option Elab.async false
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X

variable {D : KerD45Data}



attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S : Finset K} {q : ℕ} (f : Family47 S q)

noncomputable section
namespace Span47
variable {f} (s : f.Span47)

theorem msg_bound (t B H N y h zz : K[X])
    (m1 : H^2∣zz+(H*B*y).derivative) (e : N=t*y+H*h)
    (td : t.natDegree≤612000) (bd : B.natDegree≤306000)
    (hd : 2090000≤ H.natDegree) (hu : H.natDegree≤2097152)
    (nd : N.natDegree≤1664500) (zd : zz.natDegree≤3451724)
    (zflat : zz.derivative=0) :
    ∃R:K[X], R.derivative=0 ∧ H^2*R=t^2*zz+(H*B*t*N).derivative ∧ t∣R+t.derivative*B*h ∧
      (R≠0 → R.natDegree+112348≤ t.natDegree) := by
  obtain ⟨P,ep⟩ := m1
  have hn : H≠0 := by intro k;rw [k,natDegree_zero] at hd;omega
  have eq : H^2*((t*(B*h)).derivative+t^2*P)=t^2*zz+(H*B*t*N).derivative := by
    rw [e,show H*B*t*(t*y+H*h)=t^2*(H*B*y)+H^2*(t*(B*h)) by ring,derivative_add,
      derivative_mul (f:=t^2),derivative_square,zero_mul,zero_add,derivative_mul (f:=H^2),
      derivative_square,zero_mul,zero_add]
    linear_combination -t^2*ep
  let R := (t*(B*h)).derivative+t^2*P
  refine ⟨R,?_,eq,?_,?_⟩
  · have flat : P.derivative=0 := by
      have de := congrArg derivative ep
      rw [derivative_add,zflat,derivative_twice_zero,derivative_mul,
        derivative_square,zero_mul,zero_add,zero_add] at de
      exact (mul_eq_zero.mp de.symm).resolve_left (pow_ne_zero _ hn)
    unfold R
    rw [derivative_add,derivative_twice_zero,derivative_mul,derivative_square,
      flat,mul_zero,zero_mul,zero_add,zero_add]
  · refine ⟨(B*h).derivative+t*P,?_⟩
    unfold R
    rw [derivative_mul]
    linear_combination t.derivative*B*h*CharTwo.two_eq_zero (R:=K[X])
  · intro rn
    change H^2*R=_ at eq
    have d := congrArg natDegree eq
    rw [natDegree_mul (pow_ne_zero _ hn) rn,natDegree_pow] at d
    have a := natDegree_add_le (t^2*zz) (H*B*t*N).derivative
    have b := natDegree_mul_le (p:=t^2) (q:=zz)
    rw [natDegree_pow] at b
    have c := natDegree_derivative_le (H*B*t*N)
    have v := natDegree_mul_le (p:=H*B*t) (q:=N)
    have w := natDegree_mul_le (p:=H*B) (q:=t)
    have x := natDegree_mul_le (p:=H) (q:=B)
    omega

namespace Square
variable {s} (g : s.Square) (r : f.Rich)
def Mz (z : K) := L g.κ (r.l*s.wz z)
theorem md (z : K) (mn : g.Mz r z≠0) : (g.Mz r z).natDegree+843848≤2*g.t.natDegree := by
  refine cubic_deg g.κ _ g.t (part s.V (C (z^q)^4)) r.l (r.l*g.nz z)
    g.kd g.mh ?_ (part_deg s.vd (z^q) 4) r.ld mn
  rw [←r.hl]
  linear_combination r.l^4*g.wz_main z

theorem coeff_dvd (z : K) (hz : z∈S) :
    g.t^2 ∣ f.a z*g.Mz r z+r.l*f.b z*g.t.derivative^2*(g.hz z)^2 := by
  obtain ⟨k,e⟩ := s.vz_dvd z hz
  rw [g.dn,g.uz_sq] at e
  have eq : r.l*s.wz z=Ndom*(g.hz z)^4+g.t^2*(r.l*s.vz z) := by
    rw [g.wz_formula,←r.hl]
    ring
  refine ⟨f.a z*L g.κ (r.l*s.vz z)+g.t.derivative^2*r.l*k,?_⟩
  rw [Mz,eq,delta_row _ _ _ _ _ _ g.mh]
  linear_combination g.t.derivative^2*r.l*e

theorem coeff_square (z : K) (hz : z∈S) :
    ∃R : K[X], R.derivative=0 ∧ f.H^2*R=g.t^2*r.M1 z+(f.H*f.b z*g.t*g.nz z).derivative ∧
       f.a z*f.b z*g.Mz r z=r.l*R^2 := by
  obtain ⟨R,rf,main,⟨j,je⟩,rd⟩ := msg_bound g.t (f.b z) f.H (g.nz z) (f.msg z) (g.hz z)
    (r.M1 z) (r.m1 z hz) rfl g.td (f.bd z hz) f.hd f.hu (g.nd z) (r.md1 z hz) (r.flat1 z hz)
  refine ⟨R,rf,main,?_⟩
  have dvd : g.t^2∣f.a z*f.b z*g.Mz r z+r.l*R^2 := by
    obtain ⟨k,ke⟩ := g.coeff_dvd r z hz
    refine ⟨f.b z*k+r.l*j^2,?_⟩
    have js := congrArg (fun x:K[X] => x^2) je
    rw [add_pow_char _ _ 2] at js
    linear_combination f.b z*ke+r.l*js-r.l*(g.t.derivative*f.b z*g.hz z)^2*CharTwo.two_eq_zero (R:=K[X])
  by_cases pos : 0< g.t.natDegree
  · have low : (f.a z*f.b z*g.Mz r z+r.l*R^2).natDegree < (g.t^2).natDegree := by
      rw [natDegree_pow]
      apply lt_of_le_of_lt (natDegree_add_le _ _) (max_lt _ _)
      · by_cases mn : g.Mz r z=0
        · rw [mn,mul_zero,natDegree_zero];omega
        have m := g.md r z mn
        have a := natDegree_mul_le.trans (Nat.add_le_add (f.ad z hz) (f.bd z hz))
        have b := natDegree_mul_le (p:=f.a z*f.b z) (q:=g.Mz r z)
        omega
      · by_cases rn : R=0
        · rw [rn,zero_pow (by decide : 2≠0),mul_zero,natDegree_zero];omega
        have a := rd rn
        have b := natDegree_mul_le (p:=r.l) (q:=R^2)
        rw [natDegree_pow] at b
        have := r.ld
        omega
    have e : f.a z*f.b z*g.Mz r z+r.l*R^2=0 :=
      Classical.byContradiction fun n => (not_lt.mpr (natDegree_le_of_dvd dvd n)) low
    exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
  · have mn : g.Mz r z=0 := by by_contra n;have := g.md r z n;omega
    have rn : R=0 := by by_contra n;have := rd n;omega
    rw [mn,rn,zero_pow (by decide : 2≠0),mul_zero,mul_zero]
end Square

end Span47
end
end Family47

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end UnitOfFourthSquareR47
