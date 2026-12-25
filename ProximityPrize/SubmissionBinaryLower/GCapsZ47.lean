import ProximityPrize.SubmissionBinaryLower.Side65
import ProximityPrize.SubmissionBinaryLower.CpProjection65
import ProximityPrize.SubmissionBinaryLower.FourthAb47
import ProximityPrize.SubmissionBinaryLower.WallNative65
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open BetaKernel.Table B6430Wall1R
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
section
theorem ec_enough47 {x:ℕ→ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6)
  (hard:StableGuard63 x z) (e8:eighthGuard64 x z) (hx7:0≤x 7)
  (ri:wall1RowI x) (cor:wall1Correction x) (le:lossE x)
  (ar:Point39.Skip65 (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19)
   (x 4+x 5) (x 5) (x 6)):terminalPrices x z:=by
 by_contra paid
 unfold terminalPrices directObjective leadingObjective evenObjective47 at paid
 push Not at paid
 obtain ⟨di,le2,op⟩:=paid
 obtain ⟨hb1,hb2,hb3,hb4,hb5,hb6⟩:=hard
 unfold eighthGuard64 at e8
 have disj:=cut_disjunction row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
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
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)≤0:=by linarith only[s,p14,n1]
 have hzt:z≤x 1:=hz.trans p9
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold wall1Correction qDegree uDegree yDegree at cor
 unfold lossE at le
 rcases disj with cc | ⟨c,p,bb⟩
 ·obtain ⟨b0,row⟩:=ar;linarith
 ·unfold terminalSmall.Predicate33 at c
  unfold terminalSmall.Predicate35 at p
  obtain ⟨b0,row⟩:=ar;linarith
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1Hasse2 B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1500000
set_option maxRecDepth 5500
attribute [local irreducible] Ndom
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
def tsABonus6419:TerminalSiteKind→ℤ
 | .three=> -36
 | .one=> 24
 | .zero=> 33
 | _=> 0
private theorem site_lossEBonus6410 {D:KerD45Data} {z:L} {k:TerminalSiteKind}
  (atSite:TerminalSiteAt D z k):
  k.lossEBonus6410=terminalLossEBonus6410 D z:=by
 have t:=atSite.site_values.2.2
 unfold terminalLossEBonus6410
 rw[t]
 cases atSite with
 | exterior n=>
  simp only[terminalSiteCredit_exterior _ _ n]
  decide
 | high j jj eq _=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | exception j jj ex=>
  simp only[terminalSiteCredit_at _ _ _ jj,ex.1,show (2:ℕ)≠0 by decide,show (2:ℕ)≠1 by decide,ite_false]
  decide
 | three j jj eq=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (3:ℕ)≠0 by decide,show (3:ℕ)≠1 by decide,ite_false]
  decide
 | one j jj eq=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (1:ℕ)≠0 by decide,ite_true,ite_false]
  decide
 | zero j jj eq=>
  simp only[terminalSiteCredit_at _ _ _ jj,eq,show (0:ℕ)≠1 by decide,ite_true,ite_false]
  decide
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem line100_mass_eq:
  4*(B.den.natDegree:ℚ)+(spatialDegree (A.terminalY B):ℚ) =
   terminalCoordinates A B r 15+2*terminalCoordinates A B r 18-4*terminalCoordinates A B r 19:=by
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r)]
 have src:=source_coordinate (A:=A) (B:=B) (r:=r)
 have h:(spatialDegree (A.terminalY B):ℚ)=yDegree (terminalCoordinates A B r):=by
  rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
  exact_mod_cast src
 rw[h,yDegree]
 ring
private theorem rootMass_tight_of (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (places:Finset L):
  4*(∑ x∈places,terminalDerivativeCharge j J x) ≤
   4*(B.den.natDegree:ℤ)+spatialDegree (A.terminalY B):=by
 rw[NativeAlphaData.terminalY,spatialDegree_algebraMap]
 exact second_ratio_even_root_cap_tight A B j J e Jn en df gPow dPow places
private theorem native_terminal_loss_E_place_6430
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<504801)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤ j) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:G) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4))) (x:L):
  let μ:=ord x (ext (planeMap J))
  11*(ord x (ext (planeMap (A.secondG B)))-ord x (ext R))≤
   3*ord x (ext (nativeDeterminantValue p q r))+
   30*ord x (ext (A.terminalD B))+6*ord x (ext (A.terminalY B))+
   3*((2^j:ℕ):ℤ)*(μ-μ%2)+terminalLossEBonus6410 D x:=by
 let ratio:=wall1NormalizedV A B j e C₄
 let d:=ext (A.terminalD B)
 let v:=ext (A.terminalV B)
 let S:=ext data.S
 let y:=ext (A.terminalY B)
 let zd:=ext (planeMap B.den)
 let z:=(ext (planeMap e))^(2^(j-2))
 have nz₀ (f:E) (h:f≠0):ext f≠0:=(_root_.map_ne_zero ext).mpr h
 have dn:=nz₀ _ data.den_ne
 have vn:=nz₀ _ data.terminalV_ne
 have sn:=nz₀ _ data.S_ne
 have yn:=nz₀ _ (A.terminalY_ne B)
 have zn:z≠0:=pow_ne_zero _ (nz₀ _ (plane_ne en))
 have cn:C₄≠0:=fun z=> mul_ne_zero (mul_ne_zero vn sn) yn
  (by rw[←cPow,z,zero_pow (by decide)])
 have ratioN:ratio≠0:=div_ne_zero (mul_ne_zero zn (mul_ne_zero dn vn)) cn
 have rn:root≠0:=fun e=> ratioN (by unfold ratio;rw[ratioPow,e,zero_pow (by positivity)])
 have pow:(2:ℕ)^(j-2)*4=2^j:=by
  rw[←show (2:ℕ)^2=4 by decide,←pow_add,Nat.sub_add_cancel ((by decide:2≤4).trans level)]
 have zEq:z^4=zd:=by unfold z zd;rw[←pow_mul,pow,dPow,map_pow,map_pow]
 have ordR:=terminal_normalized_order x d v S y zd z C₄ dn vn sn yn zn cn zEq cPow
 have ordBase:ord x ratio=((2^(j-4):ℕ):ℤ)*ord x root:=by
  unfold ratio
  rw[ratioPow,ord_pow x rn]
 have gap:=terminal_power_ratio_gap j level (ord x ratio) (ord x root) ordBase
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D cap x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
 dsimp only
 rw[←site_lossEBonus6410 atSite]
 have nativeCharge:=terminal_power_order j J Jn x
 dsimp only at nativeCharge
 rw[←gPow] at nativeCharge
 have hH:(16:ℤ)≤((2^j:ℕ):ℤ):=by
  have base:16≤(2^j:ℕ):=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) level
  exact_mod_cast base
 have h:=pr.loss_E_6410 (ord x ratio) ((2^j:ℕ):ℤ) (terminalDerivativeCharge j J x)
  hH ordR nativeCharge.2.2.2.1 nativeCharge.2.2.2.2.1 nativeCharge.2.2.2.2.2.1
  nativeCharge.2.2.2.2.2.2 gap
 have charge:3*terminalDerivativeCharge j J x=3*((2^j:ℕ):ℤ)*
   (ord x (ext (planeMap J))-ord x (ext (planeMap J))%2):=by
  unfold terminalDerivativeCharge
  rw[extended_polynomial_order]
  ring
 rwa [charge] at h
theorem native_terminal_lossE_global_6430
  (data:A.TerminalData B r) (p0:s.P0≠0) (bn:D.gj 1≠0) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2) =
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<504801)
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  (j:ℕ) (level:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (C₄ root:G) (cPow:C₄^4=ext (A.terminalV B)*ext data.S*ext (A.terminalY B))
  (ratioPow:wall1NormalizedV A B j e C₄=root^(2^(j-4))):
  let x:=terminalCoordinates A B r
  44*(524288-x 14)+16*x 18-22*x 19 ≤
   12*x 10+60*x 17+27*x 15+4*(-13*x 6+28*x 5+30*x 4):=by
 let g:=planeMap (A.secondG B)
 let kd:=nativeDeterminantValue p q r
 let v:=A.terminalD B
 let y:=A.terminalY B
 let places:=terminalSupport (ext g) ∪ (terminalSupport (ext R) ∪ (terminalSupport (ext kd) ∪
  (terminalSupport (ext v) ∪ (terminalSupport (ext y) ∪
  (alphaThreeSites D ∪ (terminalMarkedSites (fun i=> D.k i=1) ∪ terminalMarkedSites (fun i=> D.k i=0)))))))
 have hg:terminalSupport (ext g) ⊆ places:=Finset.subset_union_left
 have hr:terminalSupport (ext R) ⊆ places:=Finset.subset_union_left.trans Finset.subset_union_right
 have hk:terminalSupport (ext kd) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have hv:terminalSupport (ext v) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right))
 have hy:terminalSupport (ext y) ⊆ places:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_right)))
 have markSub:alphaThreeSites D ∪ (terminalMarkedSites (fun i=> D.k i=1) ∪
   terminalMarkedSites (fun i=> D.k i=0)) ⊆ places:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans
   (Finset.subset_union_right.trans Finset.subset_union_right)))
 have ht:=Finset.subset_union_left.trans markSub
 have ho:=Finset.subset_union_left.trans (Finset.subset_union_right.trans markSub)
 have hz:=Finset.subset_union_right.trans (Finset.subset_union_right.trans markSub)
 have rootMass:=rootMass_tight_of A B j J e Jn en df gPow dPow places
 have marker:=terminalLossEBonus6410_sum D cap places ht ho hz
 have hpt (x:L) (_:x∈places):
   11*(ord x (ext g)-ord x (ext R)) ≤
    3*ord x (ext kd)+30*ord x (ext v)+6*ord x (ext y) +
    3*terminalDerivativeCharge j J x+terminalLossEBonus6410 D x:=by
  have h:=native_terminal_loss_E_place_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
   j level J e Jn en gPow dPow C₄ root cPow ratioPow x
  have hc:3*terminalDerivativeCharge j J x=3*((2^j:ℕ):ℤ) *
    (ord x (ext (planeMap J))-ord x (ext (planeMap J)) % 2):=by
   unfold terminalDerivativeCharge;rw[extended_polynomial_order];ring
  linarith only[h,hc]
 have hsum:=Finset.sum_le_sum hpt
 simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
  terminal_sum_degree (ext g) places hg,terminal_sum_degree (ext R) places hr,
  terminal_sum_degree (ext kd) places hk,terminal_sum_degree (ext v) places hv,
  terminal_sum_degree (ext y) places hy,marker] at hsum
 have gn:g≠0:=plane_ne data.secondG_ne
 have Rn:R≠0:=data.R_eq.symm ▸ mul_ne_zero (plane_ne data.secondG_ne) data.direction_ne
 rw[spatialDegree_extend _ _ gn,spatialDegree_extend _ _ Rn,spatialDegree_extend _ _ data.det_ne,
  spatialDegree_extend _ _ data.den_ne,spatialDegree_extend _ _ (A.terminalY_ne B)] at hsum
 have bnd:44*(spatialDegree g-spatialDegree R) ≤
   12*spatialDegree kd+120*spatialDegree v+24*spatialDegree y +
   3*(4*(B.den.natDegree:ℤ)+spatialDegree y) +
   4*(-13*(D.n3:ℤ)+28*(D.n1:ℤ)+30*(D.n0:ℤ)):=by
  linarith only[hsum,rootMass]
 have hb:=Int.cast_le (R:=ℚ).mpr bnd
 push_cast at hb
 have coords:=native_terminal_high_degrees data bn qn p0 q2 r2 width
 have hG:=coords.degree_G
 have V:=coords.degree_D
 have YD:=coords.degree_Y
 have M:=line100_mass_eq (A:=A) (B:=B) (r:=r)
 dsimp only
 change (spatialDegree g:ℚ)=_ at hG
 change (spatialDegree v:ℚ)=_ at V
 change (spatialDegree y:ℚ)=_ at YD
 have hR:terminalCoordinates A B r 14=(spatialDegree R:ℚ):=rfl
 have hK:terminalCoordinates A B r 10=(spatialDegree kd:ℚ):=rfl
 have hn0:terminalCoordinates A B r 4=(D.n0:ℚ):=rfl
 have hn1:terminalCoordinates A B r 5=(D.n1:ℚ):=rfl
 have hn3:terminalCoordinates A B r 6=(D.n3:ℚ):=rfl
 linarith only[hb,hG,V,YD,M,hR,hK,hn0,hn1,hn3]
end
section
open B6430Wall1R B6430Wall1Cuts BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1400000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
private theorem wall1_complement (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (j4:4≤j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (f:EL) (hf:rho data=f^(2^(j-2))) :
  let x:=terminalCoordinates A B r
  (wall1RowI x∧wall1Correction x∧lossE x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) 0 0)):=by
 obtain ⟨C₄,cp,rp⟩:=rho_power_normalized data j j4 e dPow f hf
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 have hw:=native_terminal_wall1_complete_global_6436 data p0 bn qn p2 q2 r2 Tn norm width
  cap primitive j j4 J e Jn en df gPow dPow C₄ f cp rp
 let x:=terminalCoordinates A B r
 dsimp only at hw
 push_cast at hw
 rw[denominator_coordinate (A:=A) (B:=B) (r:=r),
  source_coordinate (A:=A) (B:=B) (r:=r),
  u_coordinate (A:=A) (B:=B) (r:=r)] at hw
 change (Wall1RowI_x34 x)∨Wall1RowII_x34 x∨(Wall1RowIII_x38 x∧Wall1RowLossEven72_x x∧Wall1RowMass_x35 x∧rationalDerivative f=0) at hw
 have qeq:qDegree x-524288=(x 18-x 19)/2:=by unfold qDegree; ring
 change (wall1RowI x∧wall1Correction x∧lossE x)∨wall1RowII48 x∨(wall1RowIII x∧lossEven72 x∧wall1Correction x∧(EvenSmall51 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)∨EvenRows49 x ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) 0 0))
 rcases hw with hI | hII | ⟨hIII,h72,mass,hdr⟩
 ·left
  unfold Wall1RowI_x34 Wall1RowI6434 at hI
  obtain ⟨hI,cor⟩:=hI
  refine ⟨?_, ?_, ?_⟩
  ·unfold Wall1PoleRow6435 at hI
   unfold wall1RowI uDegree yDegree
   rw[qeq]
   linarith only[hI]
  ·unfold wall1Correction qDegree uDegree yDegree
   linarith only[cor]
  ·exact native_terminal_lossE_global_6430 data p0 bn qn p2 q2 r2 Tn norm width cap primitive
    j j4 J e Jn en df gPow dPow C₄ f cp rp
 ·right
  left
  unfold Wall1RowII_x34 Wall1RowII6434 at hII
  unfold wall1RowII48 uDegree yDegree
  rw[qeq]
  exact hII
 ·right
  right
  unfold Wall1RowIII_x38 Wall1RowIII6438 at hIII
  unfold Wall1RowLossEven72_x Wall1RowLossEven72_6430 at h72
  unfold wall1RowIII lossEven72 uDegree yDegree
  rw[qeq]
  have n1:0≤x 5:=by simp[x,terminalCoordinates]
  have n3:0≤x 6:=by simp[x,terminalCoordinates]
  refine ⟨by linarith only[hIII,n1,n3],by linarith only[h72],mass,?_⟩
  simpa only [natDegree_one,Nat.cast_zero] using
   third47 data ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩ 1 1 one_ne_zero one_ne_zero (freeSupport48 data) j j4 J e Jn en df gPow dPow f hf hdr
/-  The native terminal case yields one of the 64.47 leading objectives or the nonflat Hasse case at the exact maximal level. -/
theorem terminal_leading_reduction47 (input:NativeInputs A r) (zero:A.secondPhi B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤311357926+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤313582256+1145*(D.n3:ℤ))
  (hard:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:T60.narrowGuard65 D (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) :
  terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ) ∨
   (let x:=terminalCoordinates A B r
    wall1Correction x):=by
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have finish:=expense_cut rows hz hshort htight e8gate.1 hard (by positivity) (by simp only [terminalCoordinates]; positivity)
 have even:=even_cut47 rows hz hshort htight hard (by positivity) (by simp only [terminalCoordinates]; positivity) e8gate.1
 obtain ⟨j,J,e,_,Jn,en,_,gPow,dPow,df⟩:=A.second_exact_level B input.bn input.width
 rcases T60.alternatives data input e8gate j J e Jn en gPow dPow df with bill | ⟨j4,f,hf⟩
 ·exact Or.inl (finish (Or.inl bill))
 ·rcases wall1_complement data input j j4 J e Jn en df gPow dPow f hf with h | h | h
  ·obtain ⟨ri,cor,le⟩:=h
   exact Or.inr cor
  ·exact Or.inl (finish (Or.inr h))
  ·rcases h with ⟨ri,le,cor,h|h⟩
   ·exact Or.inl (even ⟨ri,le,cor,h⟩)
   exact Or.inr cor
end
section
set_option maxHeartbeats 2000000
theorem core_leading48 (input:NativeInputs A r) (zero:A.secondPhi B=0)
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤311357926+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤313582256+1145*(D.n3:ℤ))
  (hard:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (e8gate:T60.narrowGuard65 D (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ))
  (no:¬terminalPrices (terminalCoordinates A B r)
   ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)) :
  Core48 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 have cor:=(terminal_leading_reduction47 input zero short39 tight42 hard e8gate).resolve_left no
 obtain ⟨data⟩:=A.native_terminal_data B input.p0 input.bn r input.p2 input.q2 input.r2
  input.Tn zero input.norm input.width
 have rows:=native_degree_rows data input
 have hz:=reduced_leading_coordinate (A:=A) (B:=B) (r:=r)
 have hshort:let x:=terminalCoordinates A B r
        1000*x 1+1310*(2*x 4+x 5)≤311357926+1197*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr short39
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 have htight:let x:=terminalCoordinates A B r
        1000*x 1+1317*(x 4+x 5)≤313582256+1145*x 6:=by
  have c:=Int.cast_le (R:=ℚ).mpr tight42
  simp only[terminalCoordinates]
  push_cast at c ⊢
  exact c
 exact ⟨rows,hz,hshort,htight,cor,
  lt_of_not_ge (fun h=>no (Or.inr (Or.inr h))),lt_of_not_ge (fun h=>no (Or.inr (Or.inl h))),
  lt_of_not_ge (fun h=>no (Or.inl h))⟩

end
end
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
theorem second_objective_or_cap_6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (gate:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤311357926+1197*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤313582256+1145*(D.n3:ℤ))
  (hard:StableGuard63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)):
  CrossObjective6430 D∨(A.secondPhi B=0∧Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)):=by
 by_cases h:A.secondPhi B=0
 ·by_cases e8gate:T60.narrowGuard65 D (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inl (eighth_or_paid64 A B r e8gate)
  by_cases obj:terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·exact Or.inr ⟨h,core_leading48 input h short39 tight42 hard e8gate obj⟩
  left
  unfold terminalPrices directObjective leadingObjective evenObjective47 at obj
  simp only[terminalCoordinates] at obj
  unfold CrossObjective6430
  rcases obj with h₁ | h₂ | h₃
  ·left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₁ ⊢
   linarith only[h₁]
  ·right;left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₂ ⊢
   linarith only[h₂]
  ·iterate 10 right
   left
   apply (Int.cast_le (R:=ℚ)).mp
   push_cast at h₃ ⊢
   linarith only[h₃]
 ·left
  have hComp:=native_companion_bound6430 s input.p0 p q r input.qn input.p2 input.q2 input.r2
   On R T input.Tn input.norm A B h input.width gate short39 input.cap input.primitive
  unfold CrossObjective6430
  rcases hComp with bridge|e8|hComp
  · iterate 13 right
    exact bridge
  · iterate 12 right
    left
    linarith only[e8,Int.natCast_nonneg (narrow65 D).card]
  exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
   (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))))) hComp
