import ProximityPrize.SubmissionBinaryLower.Strong53
set_option linter.all false
section UnitNativeEvenExtra72
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section

/-- Keep the native data at the sixth power level. The pricing proof for this
level uses a sharper bound on the number of common roots. -/
inductive EvenSource72 : (ℕ→ℚ) → ℚ → ℚ → ℚ → ℚ → ℚ → ℚ → Prop where
 | intro
  {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
  {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
  (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^6)) (dPow:B.den=e^(2^6))
  (he:EvenPowers47 data 6):
  EvenSource72 (terminalCoordinates A B r)
    ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
    (rebate49 D cut pole) T₀.natDegree ((T₀.natDegree:ℚ) - (terminalSupport (ext (planeMap T₀))).card)
def EvenProofExtra72 (x:ℕ→ℚ) (z db dt back δ τ:ℚ):Prop:=
 ∃P:ℤ,Point39.Levels53 P∧32≤P ∧
  Point39.Witness53 .even P db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (uDegree x) (yDegree x)
   (x 4+x 5) (x 5) (x 6) (x 8-z) ∧ (P=64 → EvenSource72 x z db dt back δ τ)
theorem thirdExtra72 (data:A.TerminalData B r) (input:NativeInputs A r)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:TSupport51 data cut pole T₀)
  (j:ℕ) (level:4≤ j)
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) (hdr:rationalDerivative f=0):
  EvenSmall53 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree ∨
  EvenProofExtra72 (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) cut.natDegree pole.natDegree
   (rebate49 D cut pole) T₀.natDegree ((T₀.natDegree:ℚ) - (terminalSupport (ext (planeMap T₀))).card):=by
 have fn:f≠0:=by
  intro z
  exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have he:EvenPowers47 data j:=by
  have fe: ∀ x:L,ord x f % 2=0:=
   (ratModel_root_relations f fn).2.2.2.2.2.1 hdr
  intro x m kind pr
  dsimp only
  have hr:=rho_order data x m pr
  dsimp only at hr
  have pow:(2:ℕ)^j=2^(j-2)*4:=by
   rw[← show (2:ℕ)^2=4 by decide,← pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨v,hv⟩:=Int.dvd_iff_emod_eq_zero.mpr (fe x)
  rw[← hr,hf,ord_pow x fn,pow,hv]
  exact ⟨v,by push_cast;ring⟩
 have ge:16≤((2^j:ℕ):ℤ):=by
  have h:(2:ℕ)^4≤2^j:=Nat.pow_le_pow_right (by decide) level
  exact_mod_cast h
 have row:=even_global47 data input j (Or.inr ge) J e Jn en df gPow dPow he
 by_cases sm:j=4
 ·subst j
  left
  refine ⟨?_,evenNativeCore72 data input cut pole T₀ cn pn tn moved 4 level J e Jn en df gPow dPow he⟩
  by_cases large:31600 ≤ yDegree (terminalCoordinates A B r)
  ·right;right
   refine ⟨large,?_⟩
   exact row 365 (-70) 410 176 163 287 189 13 39 (by decide) (by decide)
     0 0 (fun _=>by simp)
     (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using AstraLog6430.evenHigh16_70 (P:=16) rfl st)
  have num:2^4*J.natDegree=524288+B.den.natDegree:=by
   have d:=(A.second_G_degree B input.bn input.width).2
   rw[gPow,natDegree_pow] at d
   exact d
  by_cases mid:13520 ≤ yDegree (terminalCoordinates A B r)
  ·right
   left
   refine ⟨mid,?_⟩
   refine row 11472 0 11038 4829 4204 6533 5454 967 1875 (by decide) (by decide)
     7217 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using AstraLog6430.evenMid16_71 st)
   intro sites
   rw[←source_coordinate (A:=A) (B:=B) (r:=r)] at large ⊢
   rcases B6444Jet.joint16Pair71 A B J e Jn en gPow dPow num sites with high|low
   ·exact False.elim (large (by exact_mod_cast high))
   have qlow:=Int.cast_le (R:=ℚ).mpr low.1
   push_cast at qlow ⊢
   linarith only[qlow]
  left
  refine ⟨le_of_not_ge mid,?_⟩
  refine row 11472 0 11038 4829 4204 3354 5454 967 1875 (by decide) (by decide)
    4038 _ ?_ (fun st=>by simpa only[sub_eq_add_neg,neg_mul,zero_mul,neg_zero] using AstraLog6430.evenLow16_70 (P:=16) rfl st)
  intro sites
  rw[←source_coordinate (A:=A) (B:=B) (r:=r)] at mid ⊢
  rcases B6444Jet.joint16Low71 A B J e Jn en gPow dPow num sites with high|low
  ·exact False.elim (mid (by exact_mod_cast high))
  have qlow:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qlow ⊢
  linarith only[qlow]
 have lvl:32≤((2^j:ℕ):ℤ):=by
  have hp:(32:ℕ)≤2^j:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show 5≤j by omega)
  exact_mod_cast hp

 have levels:=(Point39.choose53 j _ rfl lvl).1
 refine Or.inr ⟨_,levels,le_min lvl (by decide),
   evenNativeCore72 data input cut pole T₀ cn pn tn moved j level J e Jn en df gPow dPow he,?_⟩
 intro eq
 have hj:(2:ℕ)^j=2^6:=by omega
 have h:j=6:=Nat.pow_right_injective (by decide:2>(1:ℕ)) hj
 subst j
 exact EvenSource72.intro data input cut pole T₀ cn pn tn moved J e Jn en df gPow dPow he
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitNativeEvenExtra72

section UnitStrongExtra72
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R
def StrongExtra72 (x:ℕ→ℚ) (z db dt back δ τ:ℚ):Prop:=
 ((wall1RowI x∧lossE x∧Point39.Extra53 db dt back δ (x 14) ((x 18-x 19)/2) (x 10)
  (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)) ∨
 (wall1RowIII x∧lossEven72 x∧(EvenSmall53 x z db dt back δ ∨ EvenProofExtra72 x z db dt back δ τ))) ∨
 (wall1RowI x∧lossE x∧(Point39.Witness53 .f 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) ∨
  Point39.Witness53 .p 16 db dt back δ (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z)))

theorem StrongExtra72.to53 {x:ℕ→ℚ} {z db dt back δ τ:ℚ}
 (p:StrongExtra72 x z db dt back δ τ):Strong53 x z db dt back δ:=by
 rcases p with (h|⟨ri,le,h|⟨P,lev,hi,w,_⟩⟩)|h
 ·exact .inl (.inl h)
 ·exact .inl (.inr ⟨ri,le,.inl h⟩)
 ·exact .inl (.inr ⟨ri,le,.inr ⟨P,lev,hi,w⟩⟩)
 exact .inr h
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitStrongExtra72
