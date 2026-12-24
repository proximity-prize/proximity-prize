import ProximityPrize.SubmissionBinaryLower.CompanionExtendedCoverage63
import ProximityPrize.SubmissionBinaryLower.CompanionFourCollect63
import ProximityPrize.SubmissionBinaryLower.CompanionHaUCollect63
import ProximityPrize.SubmissionBinaryLower.CpTotal60
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6432
import ProximityPrize.SubmissionBinaryLower.NativeCompanionFinite6435
import ProximityPrize.SubmissionBinaryLower.GCapsZ47
import ProximityPrize.SubmissionBinaryLower.PackOfFourthVAB47








set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 850000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
private theorem map_ne48 (v:K[X]) (vn:v≠0):planeMap v≠0:=
 fun z=> vn ((IsFractionRing.injective K[X] E) (by simpa using z))
theorem source_balance48 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (bn:D.gj 1≠0) (hp:A.P=0):
  ((D.gj 2).natDegree:ℤ)+((D.gj 1).natDegree-2097152:ℤ)=
   3*spatialDegree A.layer.next-2*spatialDegree B.next:=by
 obtain ⟨k,kn,_,_,_,hy,_⟩:=A.cross_zero_proportional B hp
 have mn:Ndom≠0:=by
  intro z;have h:=locator_degree;rw[z,natDegree_zero] at h;omega
 have yn:planeMap A.Y≠0:=
  map_ne48 _ (alphaY_separable (c:=C A.eta) A.layer.coprime).ne_zero
 have fn:nativeBetaCoefficient D=A.layer.next^2*planeMap A.Y:=A.layer.factor
 have degree:=congrArg spatialDegree fn
 unfold nativeBetaCoefficient at degree
 rw[spatialDegree_div (map_ne48 _ (mul_ne_zero D.g2_ne_zero bn)) (map_ne48 _ mn),
   spatialDegree_mul (pow_ne_zero 2 A.layer.next_ne) yn,spatialDegree_pow A.layer.next_ne,
   spatialDegree_algebraMap,natDegree_mul D.g2_ne_zero bn,spatialDegree_algebraMap,locator_degree] at degree
 have snd:=B.factor
 rw[hy,map_mul,map_pow] at snd
 have sec:=congrArg spatialDegree snd
 have cn:=map_ne48 _ (C_ne_zero.mpr kn)
 rw[spatialDegree_mul (pow_ne_zero 2 B.next_ne) (mul_ne_zero (pow_ne_zero 4 cn) yn),
  spatialDegree_mul (pow_ne_zero 4 cn) yn,spatialDegree_pow B.next_ne,
  spatialDegree_pow cn,spatialDegree_algebraMap,natDegree_C] at sec
 omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.NativeAlphaData
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
section
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
section
set_option maxHeartbeats 1950000
set_option maxRecDepth 6200
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
theorem native_companion_bound6430 {D:KerD45Data}
  (s:KerD45Syzygy D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
  (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (Φn:A.secondPhi B≠0)
  (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<501249)
  (gateI:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short46:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤310202242+1195*(D.n3:ℤ))
  (cap: ∀ i,D.k i≤3)
  (primitive: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
 CompanionPB188.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 CompanionPrice63.Persistent63 ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 ((290048*1000000≤1000000*((D.W_F:ℤ)-5242874)+2433406*(D.n0:ℤ)+1216641*(D.n1:ℤ)-
   1084205*(D.n3:ℤ)-67601*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 292130*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 273747*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276925*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277836*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277982*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279690*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288808*1000000≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 278008*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288975*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287025*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 273118*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ)) ∨
 CompanionNR63.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 CompanionQA63.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)):=by
 let t:ℤ:=(D.W_F:ℤ)-5242874
 let l:ℤ:=(D.n0+D.n1:ℕ)
 let a:ℤ:=(D.gj 2).natDegree
 let h:ℤ:=((D.gj 1).natDegree:ℤ)-2097152
 let Kd:=nativeDeterminantValue p q r
 let k:=spatialDegree Kd
 let E₀:=planeMap q*nativeShiftedQuotient s q r
 let e:=spatialDegree E₀
 let ε:=max 0 (spatialDegree (planeValue s)-wY)
 let φ:=spatialDegree (rationalOdd (nativeBetaCoefficient D))
 let ρ:=spatialDegree R
 let d₁:=spatialDegree A.layer.next
 let dy:ℤ:=A.layer.den.natDegree
 let dz:ℤ:=max B.num.natDegree B.den.natDegree
 let d₂:=spatialDegree B.next
 let dp:=spatialDegree A.P
 let fo:=spatialDegree (rationalOdd A.layer.next)
 let pole:ℤ:=A.secondPhiPoleDegree B
 let z:ℤ:=(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree
 have bn:D.gj 1≠0:=fun z=> p0 (native_P0_zero_of_middle_zero s z)
 have w0:5242874≤ D.W_F:=by
  have h:=D.hWF_lo
  change 5242875≤ D.W_F+1 at h
  omega
 have w:(wY:ℤ)=1048575:=by decide
 have qdeg:=native_nonsquare_q_degree bn q qn q2 width On
 have uN:=native_shifted_quotient_nonzero s p0 q r q2 r2
 have kN:Kd≠0:=native_determinant_nonzero s p q r p2 q2 r2
 have EN:E₀≠0:=mul_ne_zero (nz _ qn) uN
 have phiCap:2*φ+ε+3≤2*t:=by
  have u:=native_wronskian_cap_with_excess s 2 1 q qn q2
  change 2*(q.natDegree:ℤ)+ε≤2*(D.W_F:ℤ)+1-2*(2:ℤ)*wY-2*(1:ℤ)*wY-2*wY at u
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold t
  omega
 have kcap:k+ε+5≤2*t:=by
  have h:=native_wronskian_quotient_cap s kN p2 q2 r2
  change k+ε+5≤2*((D.W_F:ℤ)+1-5242875) at h
  unfold t
  omega
 have fdeg:φ=d₁+2*dy:=by
  have eq:=congrArg spatialDegree A.layer.odd_eq
  have dn:=nz _ A.layer.den_ne
  rw[spatialDegree_mul A.layer.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at eq
  exact eq
 have aCap:a≤ t:=by
  have e:=D.natDegree_gj_le 2
  change (D.gj 2).natDegree≤ D.W_F+1-5242875 at e
  unfold a t
  omega
 have hCap:h+2≤ t:=by
  have e:=D.natDegree_gj_le 1
  change (D.gj 1).natDegree≤ D.W_F+1-3145725 at e
  unfold h t
  omega
 have ⟨Rn,Rlo⟩:=native_R_degree_lower_no_a_three s p0 bn p q r qn p2 q2 r2 R T Tn norm cap gateI
 have Rlo':524288+4*(D.n3:ℤ)≤ρ+k+3*l:=Rlo
 have poleLower: -spatialDegree (A.secondPhi B)≤ pole:=by
  let Φ:=extend (algebraMap K (AlgebraicClosure K)) (A.secondPhi B)
  rw[←spatialDegree_extend (algebraMap K (AlgebraicClosure K)) _ Φn]
  change -(((ratModel Φ).num.natDegree:ℤ)-(ratModel Φ).denom.natDegree)≤
   ((ratModel Φ).denom.natDegree:ℤ)
  have n0:0≤((ratModel Φ).num.natDegree:ℤ):=by positivity
  linarith only[n0]
 have poleBudget:2097152-NativeAlphaData.bound4 D s-4*dz≤4*pole:=by
  have h:=A.second_phi_infinity B Tn Φn norm
  change 2097152-NativeAlphaData.bound4 D s-4*dz≤ -4*spatialDegree (A.secondPhi B) at h
  linarith only[h,poleLower]
 have degreeBudget:4*dz+2*d₂≤ d₁:=A.second_layer_degree_lower B
 have loss:(1048576+φ)-e= -spatialDegree (nativeShiftedQuotient s q r):=by
  unfold e E₀
  rw[spatialDegree_mul (nz _ qn) uN,spatialDegree_algebraMap,qdeg]
  ring
 have finite:=native_alpha_nonzero_phi_signed_bounds6430 A B p0 bn qn r p2 q2 r2 Rn Tn Φn
  norm width cap primitive
 have polar:(e≤k∨e≤2*a+4*ρ)∧(2*a+4*ρ≤ k∨2*a+4*ρ≤ e):=by
  let b:=planeMap (C (Ndom.coeff 1))*(planeMap (D.gj 2))^2*R^4
  have cn':=nz _ (C_ne_zero.mpr locator_structure.2.1)
  have an:=nz _ D.g2_ne_zero
  have rel:E₀=Kd+b:=native_shifted_main_polar_relation s p q r p2 q2 r2 R T norm
  have bdeg:spatialDegree b=2*a+4*ρ:=by
   unfold b
   rw[spatialDegree_mul (mul_ne_zero cn' (pow_ne_zero _ an)) (pow_ne_zero _ Rn),
    spatialDegree_mul cn' (pow_ne_zero _ an),spatialDegree_pow an,spatialDegree_pow Rn,
    spatialDegree_algebraMap,spatialDegree_algebraMap,natDegree_C]
   push_cast
   simp only[a,ρ,zero_add]
  have hd:=spatialDegree_add_le (rel ▸ EN)
  rw[←rel,bdeg] at hd
  have bn':b≠0:=mul_ne_zero (mul_ne_zero cn' (pow_ne_zero 2 an)) (pow_ne_zero 4 Rn)
  have rev:b=E₀+Kd:=by
   rw[rel,add_comm Kd b,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hr:=spatialDegree_add_le (rev ▸ bn')
  rw[←rev,bdeg] at hr
  exact ⟨le_max_iff.mp hd,(le_max_iff.mp hr).symm⟩
 have comp:=native_shifted_degree_max s q r qn uN qdeg (native_r_wronskian_degree_cap s r r2)
 have zCap:z≤a:=by
  obtain ⟨g,gn,_,fact⟩:=B6407ExteriorHasse.denominator_factor (D.gj 2) D.g2_ne_zero
  have hdn:B6407ScaledShearPullback.denominator (D.gj 2)≠0:=
   fun h=> D.g2_ne_zero (by simpa [h] using fact.symm)
  have hd:=congrArg Polynomial.natDegree fact
  rw[Polynomial.natDegree_mul gn hdn] at hd
  unfold z
  unfold a
  omega
 have qcap:2*φ+1≤ a+h:=by
  have dep:(D.gj 2*D.gj 1).derivative≠0:=by rw[←q2];exact pow_ne_zero _ qn
  have deg:=natDegree_derivative_lt (fun z=> dep (derivative_of_natDegree_zero z))
  rw[←q2,natDegree_pow,natDegree_mul D.g2_ne_zero bn] at deg
  change (q.natDegree:ℤ)=1048576+φ at qdeg
  unfold a h
  omega
 have extra:(1048576+φ)-e+2*pole+d₁-2*d₂≤3*k+10*l-12*(D.n3:ℤ)+a-z:=by
  rw[loss]
  exact finite.2.1
 have od:=congrArg spatialDegree B.odd_eq
 have dn:=nz _ B.den_ne
 rw[spatialDegree_mul B.next_ne (pow_ne_zero _ dn),spatialDegree_pow dn,spatialDegree_algebraMap] at od
 have den:fo≤d₂+2*dz:=by
  change fo=d₂+2*(B.den.natDegree:ℤ) at od
  have le:(B.den.natDegree:ℤ)≤dz:=by unfold dz;exact_mod_cast le_max_right _ _
  omega
 have large:NativeAlphaData.bound4 D s-2097152<4*ρ:=by
  change max (t-a-4) (max (4*ε-4) (h-a+2*ε-2))-2097152<4*ρ
  have an:0≤a:=by unfold a;positivity
  have ln:0≤l:=by unfold l;positivity
  have en:0≤ε:=le_max_left _ _
  have v0:0≤(D.n3:ℤ):=by positivity
  change 3*t+4*l<1048576+2*(D.n3:ℤ) at gateI
  have t0:0≤t:=by unfold t;clear * - w0;omega
  clear * - kcap Rlo' gateI an ln en v0 hCap t0
  omega
 obtain ⟨ts,ru⟩:=A.companion_T_degree39 B Rn Tn Φn norm large
 have tr:=Cp60.exactT A Rn Tn norm large ts
 obtain ⟨c,V,W,cp⟩:=Cp60.native A p0 qn r p2 q2 r2 Rn Tn norm tr
 have total:=Companion32.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive c.route V (cp.old B)
 have bill:=Cp60.collect A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill61:=Cp60.collect61 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill62:=Cp60.collect62 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have bill63:=Cp60.collect63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp
 have eqd:=Cp60.distance_eq A p0 qn r p2 q2 r2 norm φ fdeg qdeg
 have plus:=Cp60.pay63 c (k-4*(D.n3:ℤ)) (-spatialDegree (nativeShiftedQuotient s q r)) pole a d₂ d₁ z l D.n1 dy ρ D.n3 (NativeAlphaData.bound4 D s) dz e φ h dp (spatialDegree T) (Cp60.height A) (Cp60.distance A)
   bill bill61 bill62 bill63
   (Cp60.collectFour63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp tr)
   (Cp60.collectHaU63 A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap primitive cp tr)
   (fun g=>Cp60.height_zero B (cp.same.mp g)) (Cp60.height_bound A bn) tr eqd
 refine companion_joint63 t l D.n3 z D.n0 D.n1 a h k e ε φ ρ d₁ dy dz d₂ dp fo
  (NativeAlphaData.bound4 D s) pole (B6407H16Total.nativeExceptional D) (by positivity) (by unfold z;positivity) (zCap.trans aCap) zCap qcap (by positivity) (by positivity)
  (by positivity) (by simp[l]) (by unfold dz;positivity) (by unfold dy;positivity)
  aCap hCap (le_max_left _ _)
  kcap phiCap fdeg poleBudget degreeBudget comp polar.1 polar.2 rfl
  (A.second_plane_degree_cap bn qn Rn p2 q2 width) Rlo' extra den ru short46 ?_
 by_cases Pzero:A.P=0
 ·left
  have inf:=A.second_phi_cross_zero_infinity B Pzero Φn bn qn r p2 q2 r2 width norm
  change -2*spatialDegree (A.secondPhi B)=2*(524288+d₁+dy)-e at inf
  refine ⟨A.source_balance48 B bn Pzero,(A.second_phi_cross_zero B Pzero Φn).2.2.2,by linarith only[inf,poleLower],?_,?_,(total.2 Pzero).2.1,?_⟩
  ·have f: -3*spatialDegree (nativeShiftedQuotient s q r)+18*pole+
     max (4*(D.n1:ℤ)) ((D.n1:ℤ)+3*z)≤18*k+4*a+6*d₂+60*l-72*(D.n3:ℤ):=
    finite.2.2 Pzero
   linarith only[loss,f]
  ·exact (total.2 Pzero).1
  ·rw[loss]
   simp only[one_mul]
   obtain ⟨aux,row⟩:=(total.2 Pzero).2.2
   have newCost:=plus.1 (cp.same.mpr Pzero)

   generalize c.route=tag at row newCost
   have fresh:=(row true).2
   have aux40:=(row true).1.1
   have add43:=(row true).1.2
   have add45:=(row false).1.2
   have row:=(row false).1.1
   cases tag with
   | eighth52=> exact Or.inl (Or.inl (Or.inl (Or.inr ⟨newCost,add45,row,aux40,add43,fresh⟩)))
   | fourth=>
    left;left;left;left
    refine ⟨newCost,?_⟩
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304+28:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤10*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))-7*pole+3*a+
     5*d₂-3*d₁-2*z+33*l-4*(D.n1:ℤ)+2*dy+(((NativeAlphaData.bound4 D s-2097152)/2+
     2*spatialDegree T)/2+7)+ρ+2*(D.n3:ℤ) at row
    change 0≤8*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-4*pole+4*a+4*d₂-3*d₁-2*z+26*l-8*(D.n1:ℤ)+2*dy+2*ρ+2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2+7) at fresh
    exact ⟨add45,by linarith only[row,lo],aux40,add43,by linarith only[fresh,lo]⟩
   | root41=> exact Or.inl (Or.inl (Or.inr (Or.inl ⟨newCost,row,aux40,add45,add43,fresh⟩)))
   | tilt41=>
    left;left
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    refine Or.inr (Or.inr ⟨newCost,row,?_,?_,?_,fresh⟩)
    ·exact aux40
    ·change 0≤4*(k-4*(D.n3:ℤ))-2*(-spatialDegree (nativeShiftedQuotient s q r))+a-z+14*l+dy+
      2*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add43
     linarith only[add43,lo]
    ·change 0≤10*(k-4*(D.n3:ℤ))-3*(-spatialDegree (nativeShiftedQuotient s q r))+6*a+2*d₂-4*z+36*l-13*(D.n1:ℤ)+5*dy+
      8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+4*ρ at add45
     linarith only[add45,lo]
   | even=>
    left;right
    refine ⟨newCost,?_⟩
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤9*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-2*pole+3*a+3*d₂-2*d₁-z+33*l-5*(D.n1:ℤ)+dy+
     8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))-pole+2*a+23*l-5*(D.n1:ℤ)+
     7*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4)+((B6407H16Total.nativeExceptional D:ℤ)+D.n3) at row
    change 0≤6*(k-4*(D.n3:ℤ))-3*pole+2*a+d₂+22*l-4*(D.n1:ℤ)+
     5*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at add45
    change 0≤27*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+9*a+6*d₂-3*d₁-5*z+86*l+28*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) at fresh
    exact ⟨add43,by linarith only[aux40,lo],by linarith only[row,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | product=>
    right;left
    refine ⟨newCost,?_⟩
    change 0≤6*(k-4*(D.n3:ℤ))+3*a-z+20*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at row
    have lo:4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    change 0≤12*(k-4*(D.n3:ℤ))-(-spatialDegree (nativeShiftedQuotient s q r))-6*pole+4*a-d₁-z+40*l-3*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at aux40
    change 0≤6*(k-4*(D.n3:ℤ))+4*a+2*d₂-4*z+22*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add43
    change 0≤9*(k-4*(D.n3:ℤ))-4*pole+3*a+d₂-z+30*l-2*(D.n1:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at add45
    change 0≤6*(k-4*(D.n3:ℤ))+2*a-z+20*l-(D.n1:ℤ)+3*(D.n3:ℤ)+
     4*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/2) at fresh
    exact ⟨by linarith only[row,lo],by linarith only[aux40,lo],by linarith only[add43,lo],by linarith only[add45,lo],by linarith only[fresh,lo]⟩
   | quotient=>
    refine Or.inr (Or.inr (Or.inl ⟨newCost,row,aux40,?_⟩))
    cases aux
    ·exact Or.inl fresh
    right
    have lo:8*(((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)/4) ≤
      NativeAlphaData.bound4 D s+4*ρ-4194304:=by
     unfold ρ
     clear * - ts
     omega
    simp only[Companion32.extra53,ite_true,Companion32.secondCap53,Companion32.Route.cap] at fresh
    linarith only[fresh,lo]
   | logarithm=> exact Or.inr (Or.inr (Or.inr ⟨newCost,row⟩))
 ·right
  have degP:2*dp+d₁+1≤ a+h:=by
   have hb:=A.first_cross_degree bn Pzero
   unfold a h dp d₁
   linarith only[hb]
  have cross38:=A.cross_degree_split6438 B bn Pzero
  have odd:d₂≤fo:=by
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   omega
  refine ⟨degP,?_,odd,?_,cross38,A.first_plane_degree_cap bn qn Pzero Rn p2 q2 width On,?_,?_⟩
  ·have f: -2*spatialDegree (nativeShiftedQuotient s q r)+2*pole ≤
     4*k+dp+d₂+14*l-16*(D.n3:ℤ):=finite.1 Pzero
   linarith only[loss,f]
  ·rw[loss]
   exact total.1 Pzero
  ·have split:=A.split_infinity_6434 B Rn Tn Φn norm large
   change fo=d₂+2*(B.den.natDegree:ℤ) at od
   rcases split with left|right
   ·exact Or.inl (by linarith only[poleLower,od,left])
   ·exact Or.inr (by linarith only[poleLower,right])
  ·obtain ⟨route,prod39,paid,paidB⟩:=Companion35.total A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width
    cap primitive Pzero
   rw[loss]
   exact ⟨paidB,paid,plus.2 (by cases g:c.zero;exact rfl;exact False.elim (Pzero (cp.same.mp g)))⟩
end
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
section
def CrossObjective6430 (D:KerD45Data):Prop:=
 (290048*1000000≤1000000*((D.W_F:ℤ)-5242874)+2433406*(D.n0:ℤ)+1216641*(D.n1:ℤ)-
   1084205*(D.n3:ℤ)-67601*((denominator (D.gj 2)).natDegree:ℤ) ∨
 292130*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((denominator (D.gj 2)).natDegree:ℤ) ∨
 273747*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276925*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277836*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277982*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279690*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288808*1000000≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 278008*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 (288975*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287025*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 273118*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ) ∨
 CompanionPB188.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 CompanionPrice63.Persistent63 ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 CompanionNR63.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 CompanionQA63.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)) ∨
 (285167*1000000≤1000000*((D.W_F:ℤ)-5242874)+2386237*(D.n0:ℤ)+1193027*(D.n1:ℤ)-
   1105623*(D.n3:ℤ)-79195*((denominator (D.gj 2)).natDegree:ℤ) ∨
 285215*1000000≤1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ)))
theorem companion_to_cross63 {D:KerD45Data} (hComp:
 CompanionPB188.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 CompanionPrice63.Persistent63 ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 ((290048*1000000≤1000000*((D.W_F:ℤ)-5242874)+2433406*(D.n0:ℤ)+1216641*(D.n1:ℤ)-
   1084205*(D.n3:ℤ)-67601*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 292130*1000000≤1000000*((D.W_F:ℤ)-5242874)+2486881*(D.n0:ℤ)+1243338*(D.n1:ℤ)-
   1104114*(D.n3:ℤ)-63521*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 273747*1000000≤1000000*((D.W_F:ℤ)-5242874)+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+63*(B6407H16Total.nativeExceptional D:ℤ) ∨
 276925*1000000≤1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+128*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277836*1000000≤1000000*((D.W_F:ℤ)-5242874)+2280921*(D.n0:ℤ)+1140374*(D.n1:ℤ)-
   1126357*(D.n3:ℤ)-109203*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+126*(B6407H16Total.nativeExceptional D:ℤ) ∨
 277982*1000000≤1000000*((D.W_F:ℤ)-5242874)+2284487*(D.n0:ℤ)+1142110*(D.n1:ℤ)-
   1125920*(D.n3:ℤ)-108072*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+117*(B6407H16Total.nativeExceptional D:ℤ) ∨
 279690*1000000≤1000000*((D.W_F:ℤ)-5242874)+2316888*(D.n0:ℤ)+1158323*(D.n1:ℤ)-
   1124016*(D.n3:ℤ)-98910*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+129*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288808*1000000≤1000000*((D.W_F:ℤ)-5242874)+2476003*(D.n0:ℤ)+1237926*(D.n1:ℤ)-
   1146104*(D.n3:ℤ)-72630*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+149*(B6407H16Total.nativeExceptional D:ℤ) ∨
 278008*1000000≤1000000*((D.W_F:ℤ)-5242874)+2276421*(D.n0:ℤ)+1138094*(D.n1:ℤ)-
   1113172*(D.n3:ℤ)-105408*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+125*(B6407H16Total.nativeExceptional D:ℤ) ∨
 288975*1000000≤1000000*((D.W_F:ℤ)-5242874)+2478426*(D.n0:ℤ)+1239127*(D.n1:ℤ)-
   1147673*(D.n3:ℤ)-72576*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+22780*(B6407H16Total.nativeExceptional D:ℤ) ∨
 287025*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+1217079*(D.n1:ℤ)-
   1122903*(D.n3:ℤ)-74742*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+31034*(B6407H16Total.nativeExceptional D:ℤ) ∨
 273118*1000000≤1000000*((D.W_F:ℤ)-5242874)+2137647*(D.n0:ℤ)+1068663*(D.n1:ℤ)-
   1070781*(D.n3:ℤ)-129025*((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ)+104*(B6407H16Total.nativeExceptional D:ℤ)) ∨
 CompanionNR63.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ) ∨
 CompanionQA63.Paid ((D.W_F:ℤ)-5242874) (D.n0:ℤ) (D.n1:ℤ) (D.n3:ℤ) (B6407H16Total.nativeExceptional D:ℤ) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ))):CrossObjective6430 D:=by
 unfold CrossObjective6430
 rcases hComp with hp|hq|(prior|nr|qa)
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))))))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq))))))))))))))
 ·rcases prior with old0|old1|old2|old3|old4|old5|old6|old7|old8|old9|old10|old11
  ·exact Or.inl old0
  ·exact Or.inr (Or.inl old1)
  ·exact Or.inr (Or.inr (Or.inl old2))
  ·exact Or.inr (Or.inr (Or.inr (Or.inl old3)))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl old4))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl old5)))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl old6))))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl old7)))))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl old8))))))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl old9))))))))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl old10)))))))))))
  ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl old11))))))))))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl nr)))))))))))))))
 ·exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (qa))))))))))))))))
theorem unpaid_of_cross63 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (bad:¬CrossObjective6430 D):
  unpaid63 (terminalCoordinates A B r) ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 have fourth:1000000*((D.W_F:ℤ)-5242874)+2244772*(D.n0:ℤ)+1122289*(D.n1:ℤ)-
   1101832*(D.n3:ℤ)-109671*((denominator (D.gj 2)).natDegree:ℤ)<276925*1000000:=by
  apply lt_of_not_ge
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 3 right
  left
  exact le_trans paid (le_add_of_nonneg_right (by positivity))
 have last:1000000*((D.W_F:ℤ)-5242874)+2378381*(D.n0:ℤ)+1189100*(D.n1:ℤ)-
   1098466*(D.n3:ℤ)-78933*((denominator (D.gj 2)).natDegree:ℤ)<285215*1000000:=by
  apply lt_of_not_ge
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 11 right
  exact paid
 have a:=Int.cast_lt (R:=ℚ).mpr fourth
 have b:=Int.cast_lt (R:=ℚ).mpr last
 simp only[unpaid63,terminalCoordinates]
 push_cast at a b ⊢
 norm_num only [show (276925:ℚ)*1000000=276925000000 by norm_num,
    show (285215:ℚ)*1000000=285215000000 by norm_num]
 exact ⟨a,b⟩
theorem second_objective_or_cap_6430 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (input:NativeInputs A r)
  (On:rationalOdd (nativeBetaCoefficient D)≠0)
  (gate:3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ))
  (short39:1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤310202242+1195*(D.n3:ℤ))
  (short41b:1000*((D.W_F:ℤ)-5242874)+1289*(2*(D.n0:ℤ)+(D.n1:ℤ))≤309384512+1209*(D.n3:ℤ))
  (tight42:1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤312344919+1142*(D.n3:ℤ)):
  CrossObjective6430 D∨(A.secondPhi B=0∧Core48 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)∧Core48.still (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)):=by
 by_cases h:A.secondPhi B=0
 ·by_cases obj:terminalPrices (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
  swap
  ·by_cases paid:CrossObjective6430 D
   ·exact Or.inl paid
   have extra:=unpaid_of_cross63 A B r paid
   exact Or.inr ⟨h,core_leading48 input h short39 short41b extra tight42 obj⟩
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
  exact companion_to_cross63 hComp
end
section
def GInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃ (p q r:K[X]) (R T:E) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q),
  NativeInputs A r∧rationalOdd (nativeBetaCoefficient D)≠0 ∧
  3*((D.W_F:ℤ)-5242874)+4*((D.n0+D.n1:ℕ):ℤ)<1048576+2*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1310*(2*(D.n0:ℤ)+(D.n1:ℤ))≤310202242+1195*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1289*(2*(D.n0:ℤ)+(D.n1:ℤ))≤309384512+1209*(D.n3:ℤ) ∧
  1000*((D.W_F:ℤ)-5242874)+1317*((D.n0:ℤ)+(D.n1:ℤ))≤312344919+1142*(D.n3:ℤ) ∧
  (¬ CrossObjective6430 D)∧A.secondPhi B=0 ∧
  Fits60 (terminalCoordinates A B r) ((denominator (D.gj 2)).natDegree:ℚ)
theorem GInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤330663)∧D.n0+D.n1≤18600 ∧
  D.n3≤17600∧212890≤(denominator (D.gj 2)).natDegree ∧
  4*((D.W_F:ℤ)-5242874)+5*((D.n0:ℤ)+D.n1)≤1048577+((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+((D.n0:ℤ)+D.n1)≤87400+((denominator (D.gj 2)).natDegree:ℤ) ∧
  2*((D.W_F:ℤ)-5242874)+4*((D.n0:ℤ)+D.n1)<3*((denominator (D.gj 2)).natDegree:ℤ) ∧
  (D.W_F:ℤ)-5242874+3*((D.n0:ℤ)+D.n1)≤341000:=by
 obtain ⟨p,q,r,R,T,A,B,input,odd,g,i,short41b,j,bad,zero,h⟩:=h
 obtain ⟨lo,hi,den,ar,siz,gap,wid,rg,_⟩:=h
 simp only[terminalCoordinates] at lo hi siz gap wid rg
 have vl:D.n0+D.n1≤18600:=by exact_mod_cast lo
 have vh:D.n3≤17600:=by exact_mod_cast hi
 refine ⟨by omega,vl,vh,by exact_mod_cast den,?_,?_,?_,?_⟩
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at siz ⊢;exact siz
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at gap ⊢;exact gap
 ·apply (Int.cast_lt (R:=ℚ)).mp;push_cast at wid ⊢;exact wid
 ·apply (Int.cast_le (R:=ℚ)).mp;push_cast at rg ⊢;exact rg
theorem GInput47.boundStrong {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤330663)∧D.n0+D.n1≤18600 ∧
  D.n3≤17600∧212890≤(denominator (D.gj 2)).natDegree:=by
 have:=h.weighted52
 omega
theorem GInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤330663)∧D.n0+D.n1≤18600 ∧
  D.n3≤17600∧212890≤(denominator (D.gj 2)).natDegree:=by
 have:=h.boundStrong
 omega
theorem GInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:GInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,_,_,input,_⟩:=h
 exact input.bn
end
end
section
open AlphaTerminalLog6430
open B6407ScaledShearPullback (denominator)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
open Fourth47
def abTail48 (D:KerD45Data):Prop:=
 1000000*((D.W_F:ℤ)-5242874)+2416768*(D.n0:ℤ)+1208279*(D.n1:ℤ)-
   1107703*(D.n3:ℤ)-74453*((denominator (D.gj 2)).natDegree:ℤ)+
   33295*(((tags47 D).card:ℤ)-D.n3)<286898000000
def AbInput47 {D:KerD45Data} (s:KerD45Syzygy D):Prop:=
 ∃f:Twin s,f.C0.derivative=0∧¬ CrossObjective6430 D ∧
 2097163+11*D.n3≤7*cost D+8*(D.n0+D.n1) ∧
 1000*cost D+1310*(2*D.n0+D.n1)≤310202242+1195*D.n3∧D.gj 1≠0∧abTail48 D
theorem AbInput47.nonzero {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  D.gj 1≠0:=by
 obtain ⟨_,_,_,_,_,mid,_⟩:=h
 exact mid
theorem AbInput47.high49 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  2097166+11*D.n3≤7*cost D+8*(D.n0+D.n1):=by
 obtain ⟨f,_⟩:=h
 have hh:=f.cap.high
 have hs:=f.cap.syz
 have hr:=f.cap.raw
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
theorem ab_num63 (t l v d:ℤ) (ln:0≤l) (vn:0≤v)
  (high:2097166+11*v≤7*t+8*l) (even:t-d+2097166+8*v≤7*t+8*l) (deg:d≤t)
  (e:1000000*t+1189100*l-1098466*v-78933*d<285215*1000000)
  (f:1000000*t+1217079*l-1122903*v-74742*d<287025*1000000):
  (t+l≤341334 ∧ v≤26562 ∧ t+l≤314773+v ∧ 4*t+5*l≤1048577+d ∧
    4*t+7*l≤1365336) ∧
  (l+v≤61527 ∧ 229278≤d ∧ t+2*l≤352333 ∧ t+l≤61527+d ∧
    2*t+3*l<3*d ∧ t+6*l≤598439):=by
 constructor
 ·refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [ln,vn,high,even,deg,e]
 ·refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith only [ln,vn,high,even,deg,f]
theorem AbInput47.estimates63 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤341334)∧D.n0+D.n1+D.n3≤61527 ∧
  D.n3≤26562∧229278≤(denominator (D.gj 2)).natDegree ∧
   cost D+(D.n0+D.n1)≤314773+D.n3 ∧
   cost D+2*(D.n0+D.n1)≤352333 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree ∧
   4*cost D+7*(D.n0+D.n1)≤1365336 ∧
   cost D+(D.n0+D.n1)≤61527+(denominator (D.gj 2)).natDegree ∧
   2*cost D+3*(D.n0+D.n1)<3*(denominator (D.gj 2)).natDegree ∧
   cost D+6*(D.n0+D.n1)≤598439:=by
 have high:=h.high49
 obtain ⟨f,_,bad,_,sh,_⟩:=h
 have even:=f.even60
 have deg:=Twin.deggcd47 _ D.g2_ne_zero
 have adeg:=(degABC D).1
 have nrow: ¬FourthRow47 D:=by
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 10 right
  right
  unfold FourthRow47 at paid
  omega
 have bonus: ¬ 287025*1000000≤1000000*((D.W_F:ℤ)-5242874)+2434298*(D.n0:ℤ)+
   1217079*(D.n1:ℤ)-1122903*(D.n3:ℤ)-74742*((denominator (D.gj 2)).natDegree:ℤ):=by
  intro paid
  apply bad
  unfold CrossObjective6430
  iterate 9 right
  left
  right
  left
  omega
 unfold FourthRow47 at nrow
 have lo:=D.hWF_lo
 unfold cost at high sh even adeg ⊢
 unfold wY at high sh lo even adeg ⊢
 have b:=ab_num63 ((D.W_F:ℤ)-5242874) ((D.n0:ℤ)+D.n1) D.n3
   (denominator (D.gj 2)).natDegree (by omega) (by omega)
   (by omega) (by omega) (by omega) (by omega) (by omega)
 omega
theorem AbInput47.all60 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤341334)∧D.n0+D.n1+D.n3≤61527 ∧
  D.n3≤26562∧229278≤(denominator (D.gj 2)).natDegree ∧
   cost D+(D.n0+D.n1)≤314773+D.n3 ∧
   cost D+2*(D.n0+D.n1)≤352333 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree:=by
 have b:=h.estimates63
 omega
theorem AbInput47.narrow {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤341334)∧D.n0+D.n1≤61527 ∧
  D.n3≤26562∧229278≤(denominator (D.gj 2)).natDegree:=by
 have:=h.all60
 omega
theorem AbInput47.bound {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
  ((D.W_F:ℤ)-5242874+(D.n0:ℤ)+(D.n1:ℤ)≤341334)∧D.n0+D.n1≤61527 ∧
  D.n3≤26562∧229278≤(denominator (D.gj 2)).natDegree:=by
 have:=h.narrow
 omega
theorem AbInput47.weighted52 {D:KerD45Data} {s:KerD45Syzygy D} (h:AbInput47 s):
   cost D+2*(D.n0+D.n1)≤352333 ∧
   4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)≤1048577+(denominator (D.gj 2)).natDegree:=
 h.all60.2.2.2.2.2
