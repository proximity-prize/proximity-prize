import ProximityPrize.SubmissionBinaryLower.FlexDisc60
set_option linter.all false

set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
open B6407NativeLabelAssembly B6402HardFactor B6402MixedDegree B6401QuotInterp
open B6407Prefix
open ProximityPrize.SubmissionBinaryLower.Darboux51
open FifthJet Sections51 Twin.Cool.Link.Root
namespace Family47
noncomputable section
local notation "φ" => algebraMap K[X] RatK
local notation "E("y")" => eval₂RingHom φ y
variable {d:Hasse RatK} (N:Native (F:=K) d)
open Move51 Module Mirror51 Grove
local notation "L" => AlgebraicClosure K
variable {dL:Hasse (FractionRing L[X])} (NL:Native (F:=L) dL)
open Sphere47 Sphere47.Crop51
open Push
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
local notation "Ω" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] Ω
local notation "V("y")" => eval₂RingHom ψ y
namespace Field44
variable {T:K[X]} {ι':Type} {R S':ι'→ L[X]}
namespace Survey
variable {ix b:ℕ} {a A:BiPoly L} (t:Survey D T ix b dL a A)
local notation "W₀" => (1048575+ix)
local notation "H₀" => (4*(1048575+ix)+cost D)
local notation "h₀" => (D.f1.map μ)
open B6407HighThreeProfile
set_option maxHeartbeats 3000000
private theorem spatial_shift_coeff {F:Type*} [Field F] (f:BiPoly F) (x y:F) (j:ℕ):
  ((taylor (C y) f).coeff j).comp (C x+X)=(shiftBi x y f).coeff j:=by
 let j₀:=compRingHom (C x+X)
 have inside:(X+C (C y):BiPoly F).map j₀=C (C y)+X:=by
  rw[Polynomial.map_add,Polynomial.map_X,Polynomial.map_C]
  change X+C ((C y).comp (C x+X))=C (C y)+X
  rw[C_comp,add_comm]
 have e:(taylor (C y) f).map j₀=shiftBi x y f:=by
  rw[taylor_apply,Polynomial.map_comp,inside]
  rfl
 have h:=congrArg (fun p:BiPoly F=> p.coeff j) e
 rw[coeff_map] at h
 exact h
private theorem shifted_f0_coefficients (D:KerD45Data) (y:K):
  (taylor (C y) D.f0).coeff 2=(D.Pj 1).comp (X^2)+(D.gj 1).derivative*C y ∧
  (taylor (C y) D.f0).coeff 4=(D.Pj 2).comp (X^2)+(D.gj 2).derivative*C y:=by
 have noShift (j:ℕ):(taylor (C y) D.f0).coeff j=(shiftBi 0 y D.f0).coeff j:=by
  have e:=spatial_shift_coeff D.f0 0 y j
  simpa only [map_zero,zero_add,comp_X] using e
 rw[noShift 2,noShift 4,D.shiftBi_f0_eq,Fin.sum_univ_three]
 constructor <;>
  simp only[Fin.val_zero,Fin.val_one,Fin.val_two,coeff_add,coeff_C_mul_X_pow] <;>
  norm_num[gj_derivative,KerD45Data.A0sh,KerD45Data.Bsh,add_comp,mul_comp,C_comp]<;>ring
theorem mid60 (j:I) (kj:2≤D.k j) (m:markFour51 D j):
 X^2∣tr51 j (D.gj 1).derivative∧X^2∣tr51 j ((D.Pj 1).comp (X^2)):=by
 rw[tr_dvd51,tr_dvd51]
 have hd:(X-C (BinaryIRSProfile.domain j))^2∣(D.gj 1).derivative:=by
  obtain ⟨u,e⟩:=m.1
  rw[e,derivative_mul,derivative_square,zero_mul,zero_add]
  exact dvd_mul_right _ _
 refine ⟨hd,?_⟩
 have g:=(pow_dvd_pow _ (by omega:2≤2*D.k j-2)).trans
   (native_even_ordinate_contact (D:=D) j 2 (.inr (.inl rfl)))
 rw[(shifted_f0_coefficients D (D.y j)).1] at g
 exact (dvd_add_left (dvd_mul_of_dvd_left hd _)).mp g
theorem tr_at60 (j:I) (r:K[X]):
 (tr51 j r).eval 0=ι (r.eval (BinaryIRSProfile.domain j)):=by
 change (taylor (ι (BinaryIRSProfile.domain j)) (r.map ι)).eval 0=_
 rw[taylor_eval,zero_add,eval_map_apply]
theorem tr_ne60 (j:I) {r:K[X]} (hr:r≠0):tr51 j r≠0:=by
 intro e
 have h:=(tr_dvd51 j (r.natDegree+1) r).mp (by rw[e]; exact dvd_zero _)
 have le:=natDegree_le_of_dvd h hr
 rw[natDegree_pow,natDegree_X_sub_C,mul_one] at le
 omega
variable {s:KerD45Syzygy D} (f:Twin s)
theorem noC60 (j:I) (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)=1):
 ¬(X-C (BinaryIRSProfile.domain j))∣f.C0:=by
 intro h
 have v:=f.paid51 j 2 (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _)
 omega
theorem notOn60 (j:I) (kj:2≤D.k j) (m:markFour51 D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)=1):s.U_eval j≠0:=by
 let x:=BinaryIRSProfile.domain j
 let l:=X-C x
 intro z
 have hp:j∈planeIndices s:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩
 have hi:j∈highPlaneSites s:=Finset.mem_filter.mpr ⟨hp,kj⟩
 by_cases dz:(delta s).eval x=0
 ·have rz:s.R.eval x=0:=by
   rw[show s.R.eval x=(delta s).eval x*D.y j from in_plane_value s hp,dz,zero_mul]
  have rn:s.R.derivative.eval x≠0:=by
   have u:=dR (RingHom.id K) x s ((vroot _ _ (delta_nonzero s)).mpr (by simpa using dz)) (by simpa using rz)
   simpa using u
  have t:(D.gj 2).eval x=0:=by
   have u:=congrArg (fun p:K[X]=>p.eval x) (syzygy_derivative s 2)
   rw[derivative_mul] at u
   change ((D.gj 2).derivative*s.R+D.gj 2*s.R.derivative).eval x=
    (delta s*((D.Pj 2).comp (X^2))).eval x at u
   rw[eval_add,eval_mul,rz,mul_zero,zero_add,eval_mul,eval_mul,dz,zero_mul] at u
   exact (mul_eq_zero.mp u).resolve_right rn
  have y:=f.m4Triple j kj m (dvd_iff_isRoot.mpr t)
  omega
 have gd:l∣loc (highPlaneSites s):=loc_factor _ _ hi
 have gn: ¬ l∣loc (off s):=by
  intro od
  have d:l^2∣Ndom:=by
   rw[loc_split s,pow_two]
   exact mul_dvd_mul (dvd_mul_of_dvd_right od _) gd
  obtain ⟨P,e⟩:=d
  have u:=f.md
  rw[e,derivative_mul,derivative_square,zero_mul,zero_add] at u
  have pc:=congrArg (fun p:K[X]=>p.eval x) u
  simp[l,Ne.symm f.mn] at pc
 have si:l^8∣(f.p^2+f.q*f.r)^2:=by
  rw[add_pow_char _ _ 2,mul_pow,f.p2,f.q2,f.r2]
  exact m4_discr51 _ _ _ _ _ m.1 m.2
 have tf:l^4∣f.p^2+f.q*f.r:=by
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:(2:ℕ)≠0)).mp
   (by rw[←pow_mul];exact si)
 rw[f.ck] at tf
 have cp1:IsCoprime l (delta s):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
  (fun h=>dz (dvd_iff_isRoot.mp h))
 have cp2:IsCoprime l (loc (off s)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr gn
 rw[show delta s*loc (highPlaneSites s)^2*loc (off s)^4*f.C0=
   (delta s*loc (off s)^4)*(loc (highPlaneSites s)^2*f.C0) by ring] at tf
 have df:=((cp1.mul_right cp2.pow_right).pow_left).dvd_of_dvd_mul_left tf
 apply noC60 f j one
 apply dvd_trans (dvd_pow_self l (by decide:2≠0))
 refine f.rootCancel51 (u:=2) x f.md ?_ (locator_root j)
 rw[loc_split s,mul_pow,mul_assoc];exact dvd_mul_of_dvd_right df _
theorem formH60 (j:I) (P Q:L[X]):
 form (Push.chart W₀ H₀ h₀ (some (point j))) 4 P Q=
 tr51 j (D.gj 2)*P^4+tr51 j (D.gj 1)*P^2*Q^2+tr51 j (D.gj 0)*Q^4:=by
 rw[tr_src51]
 norm_num[form,Finset.sum_range_succ,coeff_C_mul,coeff_X_pow,coeff_C]
 <;> ring
theorem formF60 (j:I) (P Q:L[X]):
 let u:=fun k=>tr51 j (D.gj k).derivative*P+tr51 j ((D.Pj k).comp (X^2))*Q
 form ((D.f0.map μ).map (shifted (point j))) 5 P Q=u 2*P^4+u 1*P^2*Q^2+u 0*Q^4:=by
 intro u
 unfold u
 rw[D.f0_eq_sum,Fin.sum_univ_three]
 simp only[form,Finset.sum_range_succ,coeff_map,coeff_add,coeff_C_mul_X_pow,gj_derivative,
   tr51,RingHom.comp_apply]
 norm_num<;>ring
theorem noFive60 (j:I) (kj:2≤D.k j) (m:markFour51 D j)
 (one:(f.E*f.C0^2).rootMultiplicity (BinaryIRSProfile.domain j)=1)
 (P Q:L[X]) (qe:Q.eval 0≠0) (hit:P.eval 0=ι (D.y j)*Q.eval 0)
 (H:X^5∣form (Push.chart W₀ H₀ h₀ (some (point j))) 4 P Q)
 (F:X^5∣form ((D.f0.map μ).map (shifted (point j))) 5 P Q):False:=by
 let τ:=tr51 j
 let G:=fun k=>τ (D.gj k)
 let B:=fun k=>τ (D.gj k).derivative
 let M:=fun k=>τ ((D.Pj k).comp (X^2))
 let J:=fun k=>B k*P+M k*Q
 let U:=τ s.R*Q+τ (delta s)*P
 let ξ:=loc (highPlaneSites s)^2*loc (off s)^4*f.C0
 have sy (k:Fin 3):B k*τ s.R+G k*τ s.R.derivative=τ (delta s)*M k:=by
  have d:=syzygy_derivative s k
  rw[derivative_mul] at d
  simpa only [B,G,M,delta,_root_.map_add,_root_.map_mul] using congrArg τ d
 have br (i k:Fin 3) (z:K[X]) (sq:z^2=(D.gj i*D.gj k).derivative):
    (τ z)^2*U=τ (delta s)*(G i*J k+G k*J i):=by
  rw[←_root_.map_pow,sq,derivative_mul,_root_.map_add,_root_.map_mul,_root_.map_mul]
  exact FlexDisc60.bracket (sy i) (sy k) P Q
 have ck:(τ f.p)^2+τ f.q*τ f.r=τ (delta s)*τ ξ:=by
  unfold ξ
  simpa only [_root_.map_add,_root_.map_mul,_root_.map_pow,mul_assoc] using congrArg τ f.ck
 obtain ⟨hd,hm⟩:=mid60 j kj m
 have mm:X^2∣J 1:=dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_left hm _)
 rw[formH60] at H
 rw[formF60] at F
 have nine:=FlexDisc60.discriminant P Q X (tr_ne60 j (delta_nonzero s))
   (br 2 0 _ f.p2) (br 2 1 _ f.q2) (br 1 0 _ f.r2) ck
   ((tr_dvd51 j _ _).mpr m.1) mm H F
 have un:U.eval 0≠0:=by
  have nn:ι (s.U_eval j)≠0:=(_root_.map_ne_zero_iff ι ι.injective).mpr (notOn60 f j kj m one)
  have eq:U.eval 0=ι (s.U_eval j)*Q.eval 0:=by
   unfold U τ
   rw[eval_add,eval_mul,eval_mul,tr_at60,tr_at60,hit,U_eval,delta,eval_comp,eval_pow,eval_X,
    _root_.map_add,_root_.map_mul]
   ring
  rw[eq];exact mul_ne_zero nn qe
 have cp:IsCoprime X (U*Q^4):=by
  apply irreducible_X.coprime_iff_not_dvd.mpr
  rw[X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_pow]
  exact mul_ne_zero un (pow_ne_zero _ qe)
 rw[mul_assoc,mul_pow] at nine
 have raw:(X-C (BinaryIRSProfile.domain j))^9∣ξ^2:=by
  rw[←tr_dvd51,_root_.map_pow]
  exact cp.pow.dvd_of_dvd_mul_right nine
 have tail:(X-C (BinaryIRSProfile.domain j))^1∣f.C0^2:=by
  refine f.rootCancel51 (u:=8) _ f.md ?_ (locator_root j)
  apply dvd_trans raw
  rw[loc_split s]
  exact ⟨loc (low D)^8*loc (highPlaneSites s)^4,by unfold ξ;ring⟩
 rw[pow_one] at tail
 exact noC60 f j one ((prime_X_sub_C _).dvd_of_dvd_pow tail)
