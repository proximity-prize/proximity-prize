import ProximityPrize.SubmissionBinaryLower.GroupOfFourthWr47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthDrop47
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthPanel47
import ProximityPrize.SubmissionBinaryLower.GroupOfTerminalNativeResultant6407
set_option autoImplicit false
section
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

variable {D:KerD45Data}

theorem v_univ47:Ndom=loc Finset.univ:=rfl
attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

noncomputable def v4 (P:K[X]):ℤ:=mult x (P.map i)
theorem mapN {p:K[X]} (pn:p≠0):p.map i≠0:=
  (Polynomial.map_ne_zero_iff i.injective).mpr pn

theorem vnn (p:K[X]):0≤v4 i x p:=mult_nonneg _ _

theorem vmul {p q:K[X]} (pn:p≠0) (qn:q≠0):
    v4 i x (p*q)=v4 i x p+v4 i x q:=by
  unfold v4;rw [Polynomial.map_mul,mult_mul x (mapN i pn) (mapN i qn)]

theorem vpow {p:K[X]} (pn:p≠0) (n:ℕ):
    v4 i x (p^n)=n*v4 i x p:=by
  unfold v4;rw [Polynomial.map_pow,mult_pow x (mapN i pn)]

theorem vconst (a:K):v4 i x (C a)=0:=by
  unfold v4;rw [Polynomial.map_C,mult_C]

theorem vroot {p:K[X]} (pn:p≠0):
    0 < v4 i x p↔(p.map i).eval x=0:=by
  unfold v4 mult
  rw [Int.natCast_pos,rootMultiplicity_pos (mapN i pn)]
  rfl

theorem veval (p:K[X]) (a:K):(p.map i).eval (i a)=i (p.eval a):=by
  rw [eval_map,eval₂_at_apply]

theorem vunit {p:K[X]} (u:(p.map i).eval x≠0):v4 i x p=0:=by
  have pn:p≠0:=by intro z;rw [z,Polynomial.map_zero,eval_zero] at u;contradiction
  exact le_antisymm (not_lt.mp (mt (vroot i x pn).mp u)) (vnn i x p)

theorem vtwo {p:K[X]} (pn:p≠0):
    1 < v4 i x p↔(p.map i).eval x=0∧(p.derivative.map i).eval x=0:=by
  unfold v4 mult
  rw [← derivative_map]
  change _↔(p.map i).IsRoot x∧((p.map i).derivative).IsRoot x
  rw [← one_lt_rootMultiplicity_iff_isRoot (mapN i pn)]
  omega

theorem vdvd {p q:K[X]} (qn:q≠0) (dv:p∣q):
    v4 i x p≤v4 i x q:=by
  obtain ⟨r,h⟩:=dv
  have nr:p*r≠0:=h ▸ qn
  rw [h,vmul i x (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)]
  exact le_add_of_nonneg_right (vnn i x r)

theorem vtri {p q r:K[X]} (pn:p≠0) (qn:q≠0) (rn:r≠0) (e:p=q+r):
    min (v4 i x q) (v4 i x r)≤v4 i x p ∧
    (v4 i x q≠v4 i x r→v4 i x p=min (v4 i x q) (v4 i x r)):=
  mult_triangle x (mapN i pn) (mapN i qn) (mapN i rn) (by rw [e,Polynomial.map_add])

def At4 (p:K[X]) (n:ℤ):=p≠0→n≤ v4 i x p

theorem a4 (p:K[X]):At4 i x p (v4 i x p):=fun _=> le_rfl
theorem a40 (p:K[X]):At4 i x p 0:=fun _=> vnn i x p

namespace At4
variable {i:K →+* F} {x:F} {p q:K[X]} {n m:ℤ}

theorem weaken (h:At4 i x p n) (le:m≤ n):At4 i x p m:=
  fun nz=> le.trans (h nz)

theorem mul (h:At4 i x p n) (g:At4 i x q m):At4 i x (p*q) (n+m):=by
  intro nz
  have pn:=left_ne_zero_of_mul nz
  have qn:=right_ne_zero_of_mul nz
  rw [vmul i x pn qn]
  exact add_le_add (h pn) (g qn)

theorem pow (h:At4 i x p n) (k:ℕ):At4 i x (p^k) (k*n):=by
  cases k with
  | zero=> simpa [At4] using a40 i x (1:K[X])
  | succ k=>
    intro nz
    have pn:p≠0:=by intro z;simp [z] at nz
    rw [vpow i x pn]
    exact mul_le_mul_of_nonneg_left (h pn) (by positivity)

theorem add (h:At4 i x p n) (g:At4 i x q n):At4 i x (p+q) n:=by
  intro nz
  by_cases pn:p=0
  · rw [pn,zero_add] at nz ⊢;exact g nz
  by_cases qn:q=0
  · rw [qn,add_zero] at nz ⊢;exact h nz
  exact (le_min (h pn) (g qn)).trans (vtri i x nz pn qn rfl).1

theorem deriv (h:At4 i x p n):At4 i x p.derivative (n-1):=by
  intro nz
  have pn:p≠0:=by intro z;simp [z] at nz
  have v:=h pn
  have e:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero
    (p.map i) x (by rw [derivative_map];exact mapN i nz)
  rw [derivative_map] at e
  unfold v4 mult at v ⊢
  omega

theorem hasse [CharP F 2] (h:At4 i x p n) (k:ℕ):
    At4 i x (hasseDeriv k p) (n-k):=by
  intro nz
  have pn:p≠0:=by intro z;simp [z] at nz
  have v:=h pn
  let a:=(p.map i).rootMultiplicity x
  have dv:(X-C x)^(a-k) ∣ (hasseDeriv k p).map i:=by
    obtain ⟨P,eq⟩:=pow_rootMultiplicity_dvd (p.map i) x
    rw [←hasseDeriv_map,eq]
    exact order43_loss x P a k
  have b:=(le_rootMultiplicity_iff (mapN i nz)).mpr dv
  unfold a at b
  unfold v4 mult at v ⊢
  omega
end At4

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

theorem vnode:v4 i x Ndom≤1:=by
  by_contra! h
  have v:=((vtwo i x ndomN).mp h).2
  rw [locator_structure.1,Polynomial.map_C,eval_C] at v
  exact (_root_.map_ne_zero i).mpr locator_structure.2.1 v

theorem vloc {A:Finset I} (h:0 < v4 i x (loc A)):
    ∃ j∈A,x=i (BinaryIRSProfile.domain j):=by
  have z:=(vroot i x (loc_nonzero A)).mp h
  rw [loc,Polynomial.map_prod,eval_prod,Finset.prod_eq_zero_iff] at z
  obtain ⟨j,hj,e⟩:=z
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,eval_sub,eval_X,eval_C,sub_eq_zero] at e
  exact ⟨j,hj,e⟩

theorem vsplit (S:KerD45Syzygy D):
    v4 i x Ndom=v4 i x (loc (low D))+v4 i x (loc (off S))+v4 i x (loc (highPlaneSites S)):=by
  rw [loc_split S,vmul i x (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) (loc_nonzero _),
      vmul i x (loc_nonzero _) (loc_nonzero _)]

theorem voff (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))):
    v4 i x (loc (off S))=1∧v4 i x (loc (low D))=0∧v4 i x (loc (highPlaneSites S))=0 ∧
    v4 i x Ndom=1:=by
  have a:=vnode i x
  have b:=vsplit i x S
  have c:=vnn i x (loc (low D))
  have d:=vnn i x (loc (highPlaneSites S))
  omega

theorem veven (S:KerD45Syzygy D):v4 i x (delta S)%2=0:=by
  obtain ⟨a,h⟩:=(derivative_eq_zero_iff_sq _).mp (show (delta S).derivative=0 from derivative_comp_square _)
  have an:a≠0:=by intro z;have v:=delta_nonzero S;simp [h,z] at v
  rw [h,vpow i x an]
  norm_num

theorem dR (S:KerD45Syzygy D) (h:0< v4 i x (delta S)):
    (S.R.map i).eval x=0→(S.R.derivative.map i).eval x≠0:=by
  intro r dr
  let e:K[X] →+* F:=(evalRingHom x).comp ((mapRingHom i).comp (compRingHom (X^2)))
  have hp:e S.p=0:=(vroot i x (delta_nonzero S)).mp h
  have hq:e S.q=0:=by
    change ((S.q.comp (X^2)).map i).eval x=0
    rw [S.q_comp_X_sq,Polynomial.map_pow,eval_pow,r,zero_pow (by decide)]
  have hc:e S.c=0:=by
    rw [KerD45Syzygy.R,syzygy_numerator_derivative] at dr
    exact dr
  have hg:e S.D2=0:=by
    rw [KerD45Syzygy.D2,EuclideanDomain.gcd_eq_gcd_ab]
    simp [hp,hq]
  obtain ⟨u,v,eq⟩:=S.D2_coprime_c
  have:=congrArg e eq
  simp [hg,hc] at this

theorem dR_mul (S:KerD45Syzygy D) (h:0< v4 i x (delta S)):
    S.R≠0∧v4 i x S.R≤1:=by
  have z:=dR i x S h
  have n:S.R≠0:=by intro hz;simp [hz] at z
  refine ⟨n,not_lt.mp ?_⟩
  intro b
  exact (vtwo i x n).mp b |>.elim z

theorem voffroot (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))):
    ∃ j:I,x=i (BinaryIRSProfile.domain j)∧2≤ D.k j∧S.U_eval j≠0:=by
  obtain ⟨j,hj,eq⟩:=vloc i x u
  obtain ⟨hk,no⟩:=(Finset.mem_filter.mp hj).2
  exact ⟨j,eq,hk,fun hz=> no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)⟩

theorem dR_off (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))) (h:0< v4 i x (delta S)):
    v4 i x S.R=0:=by
  obtain ⟨j,eq,_,no⟩:=voffroot i x S u
  have d:=(vroot i x (delta_nonzero S)).mp h
  apply vunit
  intro z
  rw [eq,veval] at z d
  have dz:=i.injective (d.trans (map_zero i).symm)
  have rz:=i.injective (z.trans (map_zero i).symm)
  rw [delta,eval_comp,eval_pow,eval_X] at dz
  exact no (by rw [U_eval,dz,rz,zero_mul,zero_add])

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

variable [CharP F 2]

theorem vop (a κ J:K[X]):
    At4 i x (op a κ J) (2*v4 i x a-2+v4 i x J):=by
  let A:=a4 i x a
  let B:=a4 i x J
  let C₀:=a40 i x κ
  have t:At4 i x (a*a.derivative+κ*a^2) (2*v4 i x a-1):=
    ((A.mul A.deriv).weaken (by omega)).add ((C₀.mul (A.pow 2)).weaken (by omega))
  have s:At4 i x (a*hasseDeriv 2 a+a.derivative^2+κ*a*a.derivative) (2*v4 i x a-2):=
    (((A.mul (A.hasse 2)).weaken (by omega)).add ((A.deriv.pow 2).weaken (by omega))).add
      (((C₀.mul A).mul A.deriv).weaken (by omega))
  exact ((((A.pow 2).mul (B.hasse 2)).weaken (by omega)).add
    ((t.mul B.deriv).weaken (by omega))).add (s.mul B)

namespace Frame
variable {S:KerD45Syzygy D} (f:Frame S)

theorem ve_bound:
    2*v4 i x (D.gj 2)-2+v4 i x Ndom-4*(v4 i x Ndom-v4 i x (loc (off S))-v4 i x (loc (low D))) ≤
      v4 i x f.E:=by
  have eq:=f.oe
  have nz:=mul_ne_zero (pow_ne_zero 4 (loc_nonzero (highPlaneSites S))) f.en
  let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
  have vn:At4 i x J (v4 i x Ndom):=by
    intro n
    exact vdvd i x n (dvd_mul_right _ _)
  have e:At4 i x (OpSite S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x Ndom):=by
    intro n
    have jn:J≠0:=by
      change op (D.gj 2) f.κ J ≠0 at n
      intro z;simp [z,op] at n
    exact (add_le_add_right (vn jn) _).trans (vop i x (D.gj 2) f.κ J n)
  rw [eq] at e
  have b:=e nz
  rw [vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at b
  have locs:=vsplit i x S
  omega
end Frame

namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
include p

theorem off_E (u:0< v4 i x (loc (off S))):0< v4 i x f.E:=by
  have o:=voff i x S u
  by_contra! h
  have e:=f.ve_bound i x
  have a:v4 i x (D.gj 2)=0:=by have:=vnn i x (D.gj 2);omega
  have l:=congrArg (v4 i x) p.hj
  have nn:=mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero
  have al:=mul_ne_zero nn f.en
  have n:f.H^2+Ndom*p.J^2 ≠0:=p.hj ▸ al
  have b:At4 i x f.H 1:=by
    intro v
    exact (show 1≤ v4 i x (loc (off S)) by omega).trans (vdvd i x v
      ((dvd_mul_of_dvd_right (dvd_pow (dvd_refl _) (by decide:2≠0)) _).trans f.hdiv))
  have c:At4 i x (Ndom*p.J^2) 1:=
    ((a4 i x Ndom).mul (a40 i x _)).weaken (by omega)
  have r:=(((b.pow 2).weaken (by norm_num:(1:ℤ)≤(2:ℕ)*(1:ℤ))).add c) n
  rw [vmul i x nn f.en,vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst] at l
  omega

theorem q_cover:
    v4 i x (delta S)+2*v4 i x (loc (off S))≤v4 i x f.Q+2*v4 i x f.E:=by
  rw [Frame.Q,vmul i x p.qn (loc_nonzero _)]
  have l:=vnn i x (loc (low D))
  have e:=vnn i x f.E
  have q:=vnn i x f.q
  by_cases d:0< v4 i x (delta S)
  · obtain ⟨rn,r⟩:=dR_mul i x S d
    have zr:f.r≠0:=by
      intro z
      have t:=f.rz;rw [z,zero_mul] at t
      exact mul_ne_zero p.qn (pow_ne_zero _ rn) t.symm
    have eq:=congrArg (v4 i x) f.rz
    rw [vmul i x zr (pow_ne_zero _ (delta_nonzero _)),vmul i x p.qn (pow_ne_zero _ rn),
        vpow i x (delta_nonzero _),vpow i x rn] at eq
    have a:=veven i x S
    have m:=vnn i x f.r
    by_cases u:0< v4 i x (loc (off S))
    · have h:=(voff i x S u).1
      have z:=dR_off i x S u d
      omega
    · omega
  by_cases u:0< v4 i x (loc (off S))
  · have h:=(voff i x S u).1
    have z:=p.off_E i x u
    omega
  omega

theorem wr_cover (wn:p.wr ≠0):
    v4 i x (delta S)+2*v4 i x (loc (off S))≤v4 i x p.wr+2*v4 i x f.E:=by
  have b:At4 i x f.H (v4 i x (delta S)+2*v4 i x (loc (off S))):=by
    intro v
    have t:=vdvd i x v f.hdiv
    rw [vmul i x (delta_nonzero _) (pow_ne_zero _ (loc_nonzero _)),vpow i x (loc_nonzero _)] at t
    omega
  have c:=p.q_cover i x
  have e:=vnn i x f.E
  rw [←sub_le_iff_le_add]
  exact ((((a40 i x p.g).mul b).weaken (by omega)).add
    (((a4 i x f.Q).mul (a40 i x p.J)).weaken (by omega))) wn
end Panel

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

variable [IsAlgClosed F]
omit [IsAlgClosed F] in
theorem mapD47 (P:K[X]):(P.map i).natDegree=P.natDegree:=
  natDegree_map_eq_of_injective i.injective _

omit [IsAlgClosed F] in
theorem vSum (P:K[X]) (s:Finset F):
    (∑ x∈s,v4 i x P)≤(P.natDegree:ℤ):=by
  have b:=Int.ofNat_le.mpr (sum_multiplicities_le_degree (P.map i) s)
  rw [mapD47] at b
  simpa only [v4,mult,Nat.cast_sum] using b

theorem vFull (P:K[X]) (s:Finset F) (ss:(P.map i).roots.toFinset ⊆ s):
    (∑ x∈s,v4 i x P)=(P.natDegree:ℤ):=by
  have b:=congrArg (fun n:ℕ=> (n:ℤ)) (sum_multiplicities_eq_degree (P.map i) s ss)
  rw [mapD47] at b
  simpa only [v4,mult,Nat.cast_sum] using b

namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)

theorem wr_zero [CharP F 2] (i:K →+* F):p.wr=0:=by
  by_contra wn
  let s:=((delta S).map i).roots.toFinset ∪ ((loc (off S)).map i).roots.toFinset
  have h:=Finset.sum_le_sum (s:=s) (fun x _=> p.wr_cover i x wn)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,
      vFull i (delta S) s Finset.subset_union_left,
      vFull i (loc (off S)) s Finset.subset_union_right] at h
  have k:=p.wr_small wn
  have w:=vSum i p.wr s
  have t:=vSum i f.E s
  omega

end Panel

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)

theorem vΔ:v4 i x (delta S)=2*v4 i x f.Δ:=by rw [←f.dd,vpow i x f.dn];norm_num

theorem vR (d:0< v4 i x f.Δ):At4 i x S.R (v4 i x (loc (highPlaneSites S))):=by
  intro rn
  have g:v4 i x (loc (highPlaneSites S))≤1:=by
    have:=vsplit i x S
    have:=vnode i x
    have:=vnn i x (loc (low D))
    have:=vnn i x (loc (off S))
    omega
  by_cases z:0< v4 i x (loc (highPlaneSites S))
  · obtain ⟨j,hj,hx⟩:=vloc i x z
    have hp:=(Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    have u:=(vroot i x (delta_nonzero S)).mp (by rw [f.vΔ];omega)
    rw [hx,veval] at u
    have du:=i.injective (u.trans (map_zero i).symm)
    rw [delta,eval_comp,eval_pow,eval_X] at du
    rw [KerD45Syzygy.isU0,U_eval,du,zero_mul,zero_add] at hp
    have r:=(vroot i x rn).mpr (by rw [hx,veval,hp,map_zero])
    omega
  have:=vnn i x S.R
  omega

theorem vk:At4 i x f.K0 (v4 i x f.Δ+v4 i x f.q1 - 1):=by
  rw [K0,Q,f.qd]
  exact ((a40 i x _).mul (((a4 i x _).mul (a4 i x _)).mul (a40 i x _))).deriv.weaken (by omega)

theorem vz:
    min (4*v4 i x f.Δ - 2*v4 i x (loc (highPlaneSites S))) (v4 i x f.q1) ≤
      v4 i x f.Z0+v4 i x (loc (off S)):=by
  have h:=vnn i x f.Z0
  have o:=vnn i x (loc (off S))
  have g:=vnn i x (loc (highPlaneSites S))
  by_cases d:0< v4 i x f.Δ
  case neg=> omega
  have rw0:f.Δ∣f.r:=by
    apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
    rw [f.dd,f.r2,(native_Wronskians S).2.2]
    exact dvd_mul_right _ _
  have rw1:At4 i x f.r (v4 i x f.Δ):=fun rn=> vdvd i x rn rw0
  let k:=min (4*v4 i x f.Δ - 2*v4 i x (loc (highPlaneSites S))) (v4 i x f.q1)
  have fz:At4 i x (f.r*(delta S)^2+f.q*S.R^2)
      (v4 i x f.Δ+2*v4 i x (loc (highPlaneSites S))+k):=by
    rw [f.qd]
    unfold k
    have:=f.vΔ i x
    exact ((rw1.mul ((a4 i x _).pow 2)).weaken (by omega)).add
      ((((a4 i x _).mul (a4 i x _)).mul ((f.vR i x d).pow 2)).weaken (by omega))
  rw [f.za] at fz
  have gn:=pow_ne_zero 2 (loc_nonzero (highPlaneSites S))
  have ii:=fz (mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn gn) (loc_nonzero _)) f.zn)
  rw [vmul i x (mul_ne_zero (mul_ne_zero f.dn gn) (loc_nonzero _)) f.zn,
    vmul i x (mul_ne_zero f.dn gn) (loc_nonzero _),vmul i x f.dn gn,vpow i x (loc_nonzero _)] at ii
  unfold k at ii
  omega

theorem vb:
    min (v4 i x f.q1+v4 i x f.Z0) (4*v4 i x f.Δ+3*v4 i x (loc (off S))) ≤
      v4 i x (loc (off S))+2*v4 i x f.B:=by
  have g:=(vtri i x (mul_ne_zero (loc_nonzero _) (pow_ne_zero 2 f.Bn))
    (mul_ne_zero f.q1n f.zn)
    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (delta_nonzero S)) (pow_ne_zero 3 (loc_nonzero _))) f.cn)
    f.bz).1
  rw [vmul i x (loc_nonzero _) (pow_ne_zero _ f.Bn),vpow i x f.Bn,
    vmul i x f.q1n f.zn,vmul i x (mul_ne_zero (pow_ne_zero _ (delta_nonzero S)) (pow_ne_zero _ (loc_nonzero _))) f.cn,
    vmul i x (pow_ne_zero _ (delta_nonzero S)) (pow_ne_zero _ (loc_nonzero _)),
    vpow i x (delta_nonzero S),f.vΔ,vpow i x (loc_nonzero _)] at g
  have:=vnn i x f.C0
  omega
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
namespace Frame
variable {F:Type*} [Field F] (i:K →+* F) (x:F)
noncomputable def triple49 (D:KerD45Data):=Finset.univ.filter fun j=> 3≤ D.k j

theorem triple_degree49:(loc (triple49 D)).natDegree=D.n3:=by
  unfold triple49 KerD45Data.n3
  exact loc_deg (Finset.univ.filter fun j:I=> 3≤ D.k j)

theorem vtriple49 (h:0< v4 i x (loc (triple49 D))):
    v4 i x Ndom=1∧v4 i x (loc (triple49 D))=1:=by
  have dvd:loc (triple49 D) ∣ Ndom:=by
    rw [v_univ47]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  have:=vdvd i x ndomN dvd
  have:=vnode i x
  omega

theorem shiftCore52 {S:KerD45Syzygy D} (bn:D.gj 1≠0) (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3≤ D.k j):
    At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (highPlaneSites S))) ∧
    At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5 ∧
    3≤ v4 i x (D.gj 1)∧1≤ v4 i x (D.gj 2):=by
  let ℓ:=X-C (BinaryIRSProfile.domain j)
  have ln:ℓ≠0:=X_sub_C_ne_zero _
  have lt:0 < v4 i x ℓ:=by
    apply (vroot i x ln).mpr
    rw [hj,veval];simp [ℓ]
  have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
    intro gn
    have:=vdvd i x gn d
    rw [vpow i x ln] at this
    exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
  refine ⟨?_,div 5 _ ((pow_dvd_pow _ (by omega:5≤2*D.k j-1)).trans (recv47 D j)),
      div 3 _ ((pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
        (B6407HighThreeProfile.native_middle_contact (D:=D) j)) bn,
      div 1 _ ((pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.pow_dvd_g2_of_k j)) D.g2_ne_zero⟩
  intro nz
  by_cases hg:0< v4 i x (loc (highPlaneSites S))
  case neg=> have:=vnn i x (S.R+delta S*C (D.y j));omega
  obtain ⟨k,hk,hx⟩:=vloc i x hg
  have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans hj))
  subst k
  have val:=in_plane_value S (Finset.mem_filter.mp hk).1
  have y:0< v4 i x (S.R+delta S*C (D.y j)):=by
    apply (vroot i x nz).mpr
    rw [hj,veval,eval_add,eval_mul,eval_C,val]
    simp [delta,CharTwo.add_self_eq_zero]
  have:=vnode i x
  have:=vsplit i x S
  have:=vnn i x (loc (low D))
  have:=vnn i x (loc (off S))
  omega

end Frame

private theorem v_price {h o d r z b p:ℤ} (hg:0≤ h) (oo:0≤ o) (dd:0≤ d)
    (rr:0≤ r) (ze:0≤ z) (bb:0≤ b) (pp:0≤ p) (s:h+o≤1)
    (za:min (4*d-2*h) r≤ z+o) (ba:min (r+z) (4*d+3*o)≤ o+2*b)
    (pn:min (d+(d+r-1)) b≤ p)
    (pv:r+min b (o+z+(d+r-1))≤3*d+4*o+p):2*r≤2*p+z+6*o:=by
  by_cases dz:d=0
  · omega
  by_cases q:r≤2*d
  · omega
  omega


private theorem triple_price52 {h o d r z b p a:ℤ} (hg:0≤h) (oo:0≤o) (dd:0≤d)
    (rr:0≤r) (ze:0≤z) (bb:0≤b) (pp:0≤p) (s:h+o≤1)
    (za:min (4*d-2*h) r≤z+o) (ba:min (r+z) (4*d+3*o)≤o+2*b)
    (pn:min (d+(d+r-1)) (a+b)≤ p)
    (pv:r+min b (o+z+(d+r-1))≤3*d+4*o+p)
    (atA:1≤a) (atQ:2≤d+r)
    (atZ:min (4+4*d) (d+r+2*h)≤d+2*h+o+z):
    2*r+2≤2*p+z+6*o:=by
  by_cases oh:o=0
  · by_cases dh:d=0
    · omega
    by_cases di:d=1
    · omega
    omega
  by_cases dh:d=0
  · omega
  by_cases q:r≤2*d
  · omega
  omega

namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)


private theorem triple_info52 (hit:0<v4 i x (loc (Frame.triple49 D))):
    1≤v4 i x (D.gj 2) ∧ 2≤v4 i x f.Δ+v4 i x f.q1 ∧
    min (4+4*v4 i x f.Δ) (v4 i x f.Δ+v4 i x f.q1+2*v4 i x (loc (highPlaneSites S))) ≤
      v4 i x f.Δ+2*v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S))+v4 i x f.Z0:=by
  obtain ⟨j,hj,hx⟩:=vloc i x hit
  have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
    rw [f.mm];exact mul_ne_zero ndomN f.m0)
  obtain ⟨sr,sc,hb,ha⟩:=Frame.shiftCore52 (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
  let a:=C (D.y j)
  have qv:2≤ v4 i x f.q:=by
    have v:At4 i x (f.q^2) (v4 i x (D.gj 2)+v4 i x (D.gj 1)-1):=by
      rw [f.q2];exact ((a4 i x _).mul (a4 i x _)).deriv
    have z:=v (pow_ne_zero 2 f.qn)
    rw [vpow i x f.qn] at z
    norm_num at z
    omega
  have fq:v4 i x f.q=v4 i x f.Δ+v4 i x f.q1:=by rw [f.qd,vmul i x f.dn f.q1n]
  refine ⟨ha,by omega,?_⟩
  have flat:derivative (a^2)=0:=derivative_square _
  have shift:(f.r+f.q*a^2)^2=(D.gj 1*(D.gj 2*a^4+D.gj 1*a^2+D.gj 0)).derivative:=by
    rw [add_pow_char _ _ 2,mul_pow,f.r2,f.q2]
    rw [show D.gj 1*(D.gj 2*a^4+D.gj 1*a^2+D.gj 0)=
         (D.gj 2*D.gj 1)*a^4+(D.gj 1)^2*a^2+D.gj 1*D.gj 0 by ring]
    simp only [map_add,derivative_mul,flat,derivative_fourth,derivative_square]
    ring
  have rv:At4 i x (f.r+f.q*a^2) 4:=by
    intro nn
    have a0:At4 i x ((f.r+f.q*a^2)^2) (v4 i x (D.gj 1)+5-1):=by
      rw [shift];exact ((a4 i x _).mul sc).deriv
    have n:=a0 (pow_ne_zero 2 nn)
    rw [vpow i x nn] at n
    norm_num at n
    omega
  have z0:(f.r+f.q*a^2)*(delta S)^2+f.q*(S.R+delta S*a)^2=
      f.Δ*loc (highPlaneSites S)^2*loc (off S)*f.Z0:=by
    rw [←f.za,add_pow_char (S.R) _ 2]
    linear_combination f.q*(delta S)^2*a^2*CharTwo.two_eq_zero (R:=K[X])
  have va:=rv.mul ((a4 i x (delta S)).pow 2)
  have vb:=(a4 i x f.q).mul (sr.pow 2)
  have n:=mul_ne_zero (mul_ne_zero (mul_ne_zero f.dn (pow_ne_zero 2 (loc_nonzero (highPlaneSites S))))
      (loc_nonzero (off S))) f.zn
  have v:At4 i x (f.Δ*loc (highPlaneSites S)^2*loc (off S)*f.Z0)
      (min (4+4*v4 i x f.Δ) (v4 i x f.Δ+v4 i x f.q1+2*v4 i x (loc (highPlaneSites S)))):=by
    rw [←z0]
    exact (va.weaken (by rw [f.vΔ];norm_num;omega)).add (vb.weaken (by rw [fq];norm_num <;> omega))
  have l:=v n
  rw [vmul i x (mul_ne_zero (mul_ne_zero f.dn (pow_ne_zero _ (loc_nonzero _))) (loc_nonzero _)) f.zn,
    vmul i x (mul_ne_zero f.dn (pow_ne_zero _ (loc_nonzero _))) (loc_nonzero _),
    vmul i x f.dn (pow_ne_zero _ (loc_nonzero _)),vpow i x (loc_nonzero _)] at l
  simpa using l

theorem vlocal (vn:f.V≠0):2*v4 i x f.q1+2*v4 i x (loc (Frame.triple49 D))≤2*v4 i x f.V+v4 i x f.Z0+6*v4 i x (loc (off S)):=by
  have g:=vnn i x (loc (highPlaneSites S))
  have o:=vnn i x (loc (off S))
  have r:=vnn i x f.q1
  have b:=vnn i x f.B
  have z:=vnn i x f.Z0
  have p:=vnn i x f.V
  have d:=vnn i x f.Δ
  have s:v4 i x (loc (highPlaneSites S))+v4 i x (loc (off S))≤1:=by
    have:=vsplit i x S
    have:=vnode i x
    have:=vnn i x (loc (low D))
    omega
  have pn:min (v4 i x f.Δ+(v4 i x f.Δ+v4 i x f.q1-1))
      (v4 i x (D.gj 2)+v4 i x f.B) ≤ v4 i x f.V:=by
    have c:=((a4 i x f.Δ).mul (a40 i x f.C0)).mul (f.vk i x)
    have f0:=((a40 i x (C f.γ)).mul (a4 i x (D.gj 2))).mul (a40 i x (loc (low D)))
    have h:=(f0.mul (a4 i x f.B)).mul (a40 i x f.C0.derivative)
    exact ((c.weaken (by omega)).add (h.weaken (by omega))) vn
  have pv:v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1)) ≤
      3*v4 i x f.Δ+4*v4 i x (loc (off S))+v4 i x f.V:=by
    have a:=(a4 i x f.B).mul (a40 i x f.W)
    have u:=((a4 i x (loc (off S))).mul (a4 i x f.Z0)).mul (f.vk i x)
    have v:=mul_ne_zero (mul_ne_zero (pow_ne_zero 3 f.dn) (pow_ne_zero 4 (loc_nonzero (off S)))) vn
    have h:At4 i x (f.Δ^3*loc (off S)^4*f.V)
        (v4 i x f.q1+min (v4 i x f.B) (v4 i x (loc (off S))+v4 i x f.Z0+(v4 i x f.Δ+v4 i x f.q1-1))):=by
      rw [f.price]
      exact (a4 i x f.q1).mul ((a.weaken (by omega)).add (u.weaken (by omega)))
    have n:=h v
    rw [vmul i x (mul_ne_zero (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _))) vn,
        vmul i x (pow_ne_zero _ f.dn) (pow_ne_zero _ (loc_nonzero _)),
        vpow i x f.dn,vpow i x (loc_nonzero _)] at n
    omega

  by_cases hit:0<v4 i x (loc (Frame.triple49 D))
  · obtain ⟨ha,hq,hz⟩:=f.triple_info52 i x hit
    rw [(Frame.vtriple49 i x hit).2,mul_one]
    exact triple_price52 g o d r z b p s (f.vz i x) (f.vb i x) pn pv ha hq hz
  · have h0:=vnn i x (D.gj 2)
    have bound:=v_price g o d r z b p s (f.vz i x) (f.vb i x) (by omega) pv
    omega

theorem Vlo [IsAlgClosed F] (i:K →+* F) (vn:f.V≠0):
    2*f.q1.natDegree+2*D.n3≤2*f.V.natDegree+f.Z0.natDegree+6*(loc (off S)).natDegree:=by
  let s:=(f.q1.map i).roots.toFinset ∪ ((loc (Frame.triple49 D)).map i).roots.toFinset
  have h:=Finset.sum_le_sum (s:=s) (fun x _=> f.vlocal i x vn)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at h
  rw [vFull i f.q1 s Finset.subset_union_left,
      vFull i (loc (Frame.triple49 D)) s Finset.subset_union_right,Frame.triple_degree49] at h
  have p:=vSum i f.V s
  have z:=vSum i f.Z0 s
  have o:=vSum i (loc (off S)) s
  omega
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
private theorem V_arith {t l v d u T e c z b g q r R k p y h:ℕ}
    (cap:Caps t l v (2*d:ℕ) u T e)
    (cd:c+2*d+2*u+T+5≤2*t+2*l)
    (zd:2*z+2097158≤2*t+3*(2*d+T)+4*l+2*u)
    (qq:q+l=1048576+g) (qr:q=d+r) (rd:R≤2*d+1048575+T)
    (kk:k≤ g+t+l)
    (rr:y≤3145725+t) (hh:h+l+u=2097152)
    (za:d+2*h+u+z≤ max (y+4*d) (q+2*R))
    (cdag:6*d+2*l+4*u≤ q+l+(d+l+u+z))
    (bb:u+2*b≤ max (r+z) (4*d+3*u+c))
    (vp:p≤ max (d+c+k) (t+l+b+c)):2*p+z+6*u<2*r+2*v:=by
  rcases cap with ⟨t0,l0,v0,D0,u0,T0,hg,sh,sr,rw⟩
  rcases le_max_iff.mp vp with a|a
  · clear za bb
    omega
  clear kk
  rcases le_max_iff.mp za with r1|r2 <;> rcases le_max_iff.mp bb with b1|b2 <;> omega

namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)

theorem degV:
    f.V.natDegree≤ max (f.Δ.natDegree+f.C0.natDegree+f.K0.natDegree)
     (cost D+(loc (low D)).natDegree+f.B.natDegree+f.C0.natDegree):=by
  unfold V
  apply (natDegree_add_le _ _).trans
  apply max_le_max
  · exact natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le le_rfl)
  · have c:=natDegree_derivative_le f.C0
    have d:=(degABC D).1
    have a:=(natDegree_mul_le (p:=C f.γ) (q:=D.gj 2))
    rw [natDegree_C] at a
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ (c.trans (Nat.sub_le _ _)))
    apply natDegree_mul_le.trans
    exact Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (a.trans (by omega)) le_rfl)) le_rfl

theorem degB:
    (loc (off S)).natDegree+2*f.B.natDegree≤
     max (f.q1.natDegree+f.Z0.natDegree) (2*(delta S).natDegree+3*(loc (off S)).natDegree+f.C0.natDegree):=by
  have v:=natDegree_add_le (f.q1*f.Z0) ((delta S)^2*loc (off S)^3*f.C0)
  rw [←f.bz,natDegree_mul (loc_nonzero _) (pow_ne_zero _ f.Bn),natDegree_pow] at v
  have d:=pow_ne_zero 2 (delta_nonzero S)
  have o:=pow_ne_zero 3 (loc_nonzero (off S))
  rw [natDegree_mul f.q1n f.zn,natDegree_mul (mul_ne_zero d o) f.cn,natDegree_mul d o,
    natDegree_pow,natDegree_pow] at v
  exact v

theorem Vcost (nz:f.C0.derivative≠0):
    2*f.V.natDegree+f.Z0.natDegree+6*(loc (off S)).natDegree<2*f.q1.natDegree+2*D.n3:=by
  have qq:f.Q.natDegree=f.q.natDegree+(loc (low D)).natDegree:=by
    rw [Q,natDegree_mul f.qn (loc_nonzero _)]
  have qr:f.q.natDegree=f.Δ.natDegree+f.q1.natDegree:=by rw [f.qd,natDegree_mul f.dn f.q1n]
  have dd:(delta S).natDegree=2*f.Δ.natDegree:=by rw [←f.dd,natDegree_pow]
  have h:(loc (highPlaneSites S)).natDegree+(loc (low D)).natDegree+
      (loc (off S)).natDegree=2097152:=by rw [loc_deg,loc_deg,loc_deg];have:=loc_sum S;omega
  have rd:f.r.natDegree≤3145725+cost D:=by
    have r:=prodD47 (D.gj 1) (D.gj 0)
    rw [←f.r2,natDegree_pow] at r
    have a:=(degABC D).2
    norm_num [wY] at a
    omega
  have z:=f.za_deg
  have b:=f.degB
  have ca:=f.cap
  have dc:=f.cd
  have dz:=f.zd
  have v:=f.Cdagger nz
  have y:f.Y.natDegree=f.Δ.natDegree+(loc (low D)).natDegree+(loc (off S)).natDegree+f.Z0.natDegree:=by
    rw [«Y»,natDegree_mul (mul_ne_zero (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _)) f.zn,
      natDegree_mul (mul_ne_zero f.dn (loc_nonzero _)) (loc_nonzero _),natDegree_mul f.dn (loc_nonzero _)]
  rw [dd] at z b ca dc dz v
  rw [qq] at v
  have r:S.R.natDegree≤2*f.Δ.natDegree+1048575+over47 S:=by
    unfold over47;rw [dd];norm_num [wY];clear * - f;omega
  rw [y,show 3*(2*f.Δ.natDegree)=6*f.Δ.natDegree by ring] at v
  rw [show 2*(2*f.Δ.natDegree)=4*f.Δ.natDegree by ring] at z b
  exact V_arith ca dc dz (qq.symm.trans (f.deg_Q f.gn)) qr r f.degK0 rd h z v b f.degV
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)

theorem Vzero (nz:f.C0.derivative≠0):f.V=0:=by
  by_contra v
  exact not_lt.mpr (f.Vlo (algebraMap K (AlgebraicClosure K)) v) (f.Vcost nz)

theorem KC (nz:f.C0.derivative≠0):
    f.Δ*f.C0*f.K0=C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative:=
  (eq_neg_of_add_eq_zero_left (show _+_=0 from f.Vzero nz)).trans (CharTwo.neg_eq _)

theorem Kn (nz:f.C0.derivative≠0):f.K0≠0:=by
  intro z
  have v:=f.KC nz
  rw [z,mul_zero] at v
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero f.γn D.g2_ne_zero) (loc_nonzero _)) f.Bn) nz v.symm

theorem HK (nz:f.C0.derivative≠0):
    C f.γ*f.H=loc (off S)^2*delta S*f.K0:=by
  have eq:delta S*f.C0*f.K0=C f.γ*(D.gj 2*f.Δ*loc (low D)*f.B)*f.C0.derivative:=by
    rw [←f.dd];linear_combination f.Δ*f.KC nz
  have hd:=congrArg derivative eq
  have kd:f.K0.derivative=0:=derivative_twice_zero _
  have dd:(delta S).derivative=0:=derivative_comp_square _
  rw [derivative_mul,kd,derivative_mul,dd,derivative_mul,derivative_twice_zero,
    derivative_mul,derivative_C] at hd
  apply mul_right_cancel₀ nz
  unfold H
  linear_combination -loc (off S)^2*hd

theorem BW (nz:f.C0.derivative≠0):f.B*f.W=loc (off S)*f.Z0*f.K0:=by
  have v:=f.price
  rw [f.Vzero nz,mul_zero] at v
  exact (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp v.symm).resolve_left f.q1n)).trans (CharTwo.neg_eq _)

theorem WZ (nz:f.C0.derivative≠0):
    f.Δ*f.C0*f.W=C f.γ*D.gj 2*loc (low D)*loc (off S)*f.Z0*f.C0.derivative:=by
  apply mul_right_cancel₀ (f.Kn nz)
  linear_combination f.W*f.KC nz+C f.γ*D.gj 2*loc (low D)*f.C0.derivative*f.BW nz

theorem Pn (nz:f.C0.derivative≠0):f.P≠0:=by
  rw [f.PW]
  apply mul_ne_zero D.g2_ne_zero
  intro z
  have v:=f.BW nz
  rw [z,mul_zero] at v
  exact mul_ne_zero (mul_ne_zero (loc_nonzero _) f.zn) (f.Kn nz) v.symm
end Twin

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
theorem twin47 (S:KerD45Syzygy D) (p q r κ:K[X])
    (p0:S.P0≠0) (p2:p^2=(D.gj 2*D.gj 0).derivative)
    (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
    (mid:D.gj 1≠0) (qn:q≠0)
    (sh:1000*cost D+1310*(D.n0+D.n1)≤303070000+1195*D.n3)
    (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree≤0)
    (ne:OpSite S κ≠0):Nonempty (Twin S):=by
  obtain ⟨md,mn,_⟩:=locator_structure
  obtain ⟨E,en,oe,eh⟩:=get_residual S κ mh ne
  obtain ⟨cap,slack⟩:=residual_caps S κ E kd en oe eh sh
  obtain ⟨Δ,de⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_comp_square S.p)
  have dd:Δ^2=delta S:=de.symm
  have dn:Δ≠0:=by intro z;apply delta_nonzero S;rw [←dd,z,zero_pow (by decide:2≠0)]
  obtain ⟨q1,qd⟩:=delta_qq S q Δ dd q2
  obtain ⟨C0,cn,ck,cd⟩:=split_Q47 S p q r p2 q2 r2
  obtain ⟨Z0,zn,za,zd⟩:=split_A47 S q r Δ p0 dd q2 r2
  obtain ⟨B,by0,bz⟩:=split_B47 _ _ _ _ _ _ _ _ _ _ _ dn (loc_nonzero _) dd qd ck za
  obtain ⟨m,mm⟩:=middle_m D
  have m0:m≠0:=by intro z;rw [z,mul_zero] at mm;exact mul_ne_zero mid (pow_ne_zero _ (loc_nonzero _)) mm
  obtain ⟨g,gg,qq⟩:=middle_g47 Ndom _ _ q m _ _ md mm q2
  let μ:=Ndom.coeff 1
  obtain ⟨γ0,γe⟩:=(derivative_eq_zero_iff_sq (C μ)).mp derivative_C
  let γ:=γ0.eval 0
  have mg:γ^2=μ:=by rw [show γ=γ0.eval 0 from rfl,←eval_pow,←γe,eval_C]
  have ff:=polyFt _ _ _ (delta S) S.R p q r p2 q2 r2
  rw [by0,za] at ff
  obtain ⟨J,jq,js,jd,hj⟩:=twin_flat47 κ Ndom (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R q (q*loc (low D)) q1 E (loc (highPlaneSites S)) (loc (off S)) (loc (low D)) B g m Δ C0 Z0 μ γ
    mn md mh mg dd (delta_nonzero S) (loc_nonzero _) (mul_ne_zero qn (loc_nonzero _))
    (loc_split S) mm rfl qd qq bz ff oe
  exact ⟨⟨μ,γ,κ,E,B,p,q,r,m,g,J,Δ,q1,C0,Z0,mn,mg,md,mh,kd,en,oe,q2,p2,r2,
    p0,qn,m0,mm,gg,qq,dd,dn,qd,cn,ck,cd,zn,za,zd,by0,bz,jq,js,jd,hj,cap,slack⟩⟩

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

noncomputable def ph (S:KerD45Syzygy D):=
    polyF (D.gj 2) (D.gj 1) (D.gj 0) (delta S) S.R

theorem ph_at (S:KerD45Syzygy D) (j:I) (h:2≤ D.k j):
    (ph S).eval (BinaryIRSProfile.domain j) =
       (D.gj 2).eval (BinaryIRSProfile.domain j)*(S.U_eval j)^4:=by
  let z:=BinaryIRSProfile.domain j
  have b:(D.gj 1).eval z=0:=by
    apply dvd_iff_isRoot.mp
    rw [←pow_one (X-C z)]
    exact (pow_dvd_pow _ (by omega:1≤2*D.k j-3)).trans
      (B6407HighThreeProfile.native_middle_contact (D:=D) j)
  have f:(D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0).eval z=0:=by
    apply dvd_iff_isRoot.mp
    rw [←pow_one (X-C z)]
    exact (pow_dvd_pow _ (by omega:1≤2*D.k j-1)).trans (recv47 D j)
  simp only [eval_add,eval_mul,eval_pow,eval_C,b,zero_mul,add_zero] at f
  have c:=(eq_neg_of_add_eq_zero_right f).trans (CharTwo.neg_eq _)
  have ue:S.U_eval j=(delta S).eval z*D.y j+S.R.eval z:=by
    rw [U_eval,delta,eval_comp,eval_pow,eval_X]
  apply Eq.trans _ (congrArg (fun y:K=> (D.gj 2).eval z*y^4) ue.symm)
  rw [show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow]
  unfold ph polyF
  change _=(D.gj 2).eval z*_
  simp only [eval_add,eval_mul,eval_pow,←show z=BinaryIRSProfile.domain j from rfl,
    c,b,zero_mul,add_zero,show (2:ℕ)^2=4 from rfl]
  ring

theorem vout (S:KerD45Syzygy D) (u:0< v4 i x (loc (off S))) (a:v4 i x (D.gj 2)=0):
    v4 i x (ph S)=0:=by
  obtain ⟨j,eq,k,no⟩:=voffroot i x S u
  have hz:((D.gj 2).map i).eval x≠0:=by
    intro z;have:=(vroot i x D.g2_ne_zero).mpr z;omega
  apply vunit
  rw [eq,veval] at hz ⊢
  rw [ph_at S j k,map_mul,map_pow]
  exact mul_ne_zero hz (pow_ne_zero _ ((_root_.map_ne_zero i).mpr no))

theorem vpole (S:KerD45Syzygy D) (fn:ph S≠0) (d:0< v4 i x (delta S))
    (le:v4 i x (D.gj 2)<2*(v4 i x (delta S)-v4 i x S.R)):
    v4 i x (ph S)=v4 i x (D.gj 2)+4*v4 i x S.R:=by
  let w:=v4 i x (D.gj 2)+4*v4 i x S.R
  have r:=(dR_mul i x S d).1
  let B:=D.gj 1*delta S^2*S.R^2+D.gj 0*delta S^4
  have av:v4 i x (D.gj 2*S.R^4)=w:=by
    rw [vmul i x D.g2_ne_zero (pow_ne_zero _ r),vpow i x r]
    unfold w;omega
  have bv:At4 i x B (w+1):=by
    have d4:=a4 i x (delta S)
    have r4:=a4 i x S.R
    have a4n:=vnn i x (D.gj 2)
    unfold w
    exact ((((a40 i x _).mul (d4.pow 2)).mul (r4.pow 2)).weaken (by omega)).add
        (((a40 i x _).mul (d4.pow 4)).weaken (by omega))
  have eq:ph S=D.gj 2*S.R^4+B:=add_assoc _ _ _
  by_cases z:B=0
  · rw [eq,z,add_zero];exact av
  have b:=bv z
  have t:=(vtri i x fn (mul_ne_zero D.g2_ne_zero (pow_ne_zero 4 r)) z eq).2 (by omega)
  exact t.trans ((min_eq_left (by omega)).trans av)

theorem vparity (S:KerD45Syzygy D) (d:0< v4 i x (delta S)):
    v4 i x (D.gj 2)+v4 i x S.R≠1:=by
  have rn:=(dR_mul i x S d).1
  have n:=mul_ne_zero D.g2_ne_zero rn
  intro one
  rw [←vmul i x D.g2_ne_zero rn] at one
  have g:=(vroot i x n).mp (by omega)
  have dg:((D.gj 2*S.R).derivative.map i).eval x=0:=by
    have z:=(vroot i x (delta_nonzero S)).mp d
    unfold delta at z
    rw [syzygy_derivative S 2,Polynomial.map_mul,eval_mul,z,zero_mul]
  have:=(vtwo i x n).mpr ⟨g,dg⟩
  omega

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

noncomputable def tags47 (D:KerD45Data):=Finset.univ.filter
    (fun j=> 2≤ D.k j∧(D.gj 2).eval (BinaryIRSProfile.domain j)=0)
noncomputable def marked47 (D:KerD45Data):=
    (tags47 D).image (fun j=> i (BinaryIRSProfile.domain j))

theorem marked_card (h:(tags47 D).card≤120000):(marked47 i D).card≤120000:=
  Finset.card_image_le.trans h

theorem marked_site (n:v4 i x Ndom=1) (l:v4 i x (loc (low D))=0)
    (a:1≤ v4 i x (D.gj 2)):x∈marked47 i D:=by
  obtain ⟨j,_,eq⟩:=vloc i x (A:=Finset.univ) (by rw [←v_univ47];omega)
  apply Finset.mem_image.mpr
  refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,eq.symm⟩
  · by_contra! h
    have d:=loc_factor j (low D) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have z:(loc (low D)).eval (BinaryIRSProfile.domain j)=0:=dvd_iff_isRoot.mp d
    have v:=(vroot i x (loc_nonzero (low D))).mpr (by rw [eq,veval,z,map_zero])
    omega
  · have z:=(vroot i x D.g2_ne_zero).mp (by omega)
    rw [eq,veval] at z
    exact i.injective (z.trans (map_zero i).symm)

namespace Frame
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
variable [CharP F 2]
set_option maxHeartbeats 2100000
theorem op_shift49 (f:Frame S) (y:K):
    op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
      (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
       loc (highPlaneSites S)^4*f.E:=by
  obtain ⟨Δ,hd⟩:=(derivative_eq_zero_iff_sq _).mp
    (show (delta S).derivative=0 from derivative_comp_square _)
  have dd:Δ^2=delta S:=hd.symm
  rw [←f.oe]
  unfold OpSite
  change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
  rw [show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
         (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
       Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
           rw [add_pow_char _ _ 2,←dd]
           linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
      op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
      op_aM _ _ _ f.mh,mul_zero,add_zero]

include p in
theorem v_bound49 (h:0< v4 i x (loc (triple49 D))):
    1≤ v4 i x (D.gj 2)∧3≤ v4 i x (D.gj 1) ∧
    2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (highPlaneSites S)))
      (5+2*v4 i x (delta S))≤4*v4 i x (loc (highPlaneSites S))+v4 i x f.E:=by
  obtain ⟨j,hj,hx⟩:=vloc i x h
  obtain ⟨r,c,b,a⟩:=shiftCore52 (S:=S) i x (left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by rw [p.mm];exact mul_ne_zero ndomN p.mn)) j hx (Finset.mem_filter.mp hj).2
  refine ⟨a,b,?_⟩
  let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
      (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
  have he:op (D.gj 2) f.κ J=loc (highPlaneSites S)^4*f.E:=f.op_shift49 (D.y j)
  have hn:op (D.gj 2) f.κ J ≠0:=by
    rw [he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
  have jn:J≠0:=by intro z;simp [z,op] at hn
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((a4 i x (delta S)).pow 2)
  have jv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  have ov:=vop i x (D.gj 2) f.κ J hn
  rw [he,vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at ov
  have:=vtriple49 i x h
  unfold J at ov
  norm_num at jv ov
  omega

include p in
theorem extra52 (A B:K[X]) (an:A≠0) (bn:B≠0)
    (eq:C f.μ*D.gj 2*f.E=A^4+Ndom*B^4)
    (ht:0<v4 i x (loc (triple49 D))):
    v4 i x (loc (triple49 D))=1 ∧ 1≤v4 i x B ∧ 3+v4 i x (loc (off S))≤v4 i x f.E ∧
      v4 i x Ndom=1 ∧ 1≤v4 i x (D.gj 2):=by
  obtain ⟨av,bv,ov⟩:=v_bound49 i x p ht
  obtain ⟨vn,vt⟩:=vtriple49 i x ht
  have l:=vnn i x (loc (low D))
  have o:=vnn i x (loc (off S))
  have g:=vnn i x (loc (highPlaneSites S))
  have hs:=vsplit i x S
  have d:=vnn i x (delta S)
  have ta:=vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en)
    (pow_ne_zero 4 an) (mul_ne_zero ndomN (pow_ne_zero 4 bn)) eq
  rw [vpow i x an,vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
      vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,vmul i x ndomN (pow_ne_zero _ bn),vpow i x bn] at ta
  norm_num at ta
  omega

end Frame

namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
include p

theorem ph_nz:ph S≠0:=by
  have t:=mul_ne_zero (mul_ne_zero (mul_ne_zero ndomN p.mn) (pow_ne_zero 4 (delta_nonzero S))) (pow_ne_zero 2 f.pn)
  rw [←p.ff] at t
  exact right_ne_zero_of_mul t

theorem vPhi (rel:f.Q^2*f.E=p.m*f.H^2) (hn:f.H≠0):
    2*v4 i x f.H=v4 i x f.E+3*v4 i x Ndom+2*(v4 i x f.B-v4 i x (loc (low D)))-
      (v4 i x (ph S)-4*v4 i x (delta S)):=by
  have a:=congrArg (v4 i x) rel
  rw [vmul i x (pow_ne_zero _ p.nQ) f.en,vmul i x p.mn (pow_ne_zero _ hn),
      vpow i x p.nQ,vpow i x hn] at a
  have b:=congrArg (v4 i x) (show f.Q^2*ph S=_ from p.ff)
  rw [vmul i x (pow_ne_zero _ p.nQ) p.ph_nz,vpow i x p.nQ,
      vmul i x (mul_ne_zero (mul_ne_zero ndomN p.mn) (pow_ne_zero _ (delta_nonzero _))) (pow_ne_zero _ f.pn),
      vmul i x (mul_ne_zero ndomN p.mn) (pow_ne_zero _ (delta_nonzero _)),
      vmul i x ndomN p.mn,vpow i x (delta_nonzero _),vpow i x f.pn] at b
  have c:=congrArg (v4 i x) f.pe
  rw [vmul i x (mul_ne_zero (loc_nonzero _) (loc_nonzero _)) f.bn,vmul i x (loc_nonzero _) (loc_nonzero _)] at c
  have d:=vsplit i x S
  omega

end Panel

namespace Frame
variable {S:KerD45Syzygy D} (f:Frame S)

theorem vdiff (hn:f.H≠0):
    v4 i x (delta S)+2*(v4 i x (loc (off S))+v4 i x (loc (low D)))+
    v4 i x (D.gj 2)+(v4 i x f.B-v4 i x (loc (low D)))-1≤v4 i x f.H:=by
  have a:=(a4 i x (delta S)).mul ((a4 i x (loc (off S))).pow 2)
  have b:=((a4 i x (D.gj 2)).mul (a4 i x (loc (low D)))).mul (a4 i x f.B)
  have h:=(a.mul b.deriv) hn
  change _≤v4 i x f.H at h
  omega

theorem vh:
    v4 i x (delta S)+2*v4 i x (loc (off S))-2*v4 i x (loc (low D)) ≤
      2*(v4 i x f.B-v4 i x (loc (low D))):=by
  have h:=vdvd i x (pow_ne_zero _ f.bn) f.bd
  rw [vmul i x (delta_nonzero _) (pow_ne_zero _ (loc_nonzero _)),
    vpow i x (loc_nonzero _),vpow i x f.bn] at h
  omega

end Frame

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
variable {F:Type*} [Field F] (i:K →+* F) (x:F)

namespace Panel
variable {S:KerD45Syzygy D} {f:Frame S} (p:Panel f)
include p

theorem onSites [CharP F 2] (A B:K[X]) (h:f.H=A^2)
    (hn:f.H≠0) (rel:f.Q^2*f.E=p.m*f.H^2):
    ∃ b r y:ℤ,Site (v4 i x (delta S)) b (v4 i x f.E) (v4 i x Ndom)
      (v4 i x (loc (low D))) (v4 i x (loc (off S))) (v4 i x (D.gj 2)) r
      (v4 i x A) (v4 i x B) y (if x∈marked47 i D then 1 else 0):=by
  have a:A≠0:=by intro z;simp [h,z] at hn
  have ah:=congrArg (v4 i x) h
  rw [vpow i x a] at ah
  refine ⟨v4 i x f.B-v4 i x (loc (low D)),v4 i x S.R,v4 i x (ph S)-4*v4 i x (delta S),
    vnn i x _,veven i x S,f.vh i x,vnn i x _,⟨vnn i x _,vnode i x⟩,
    vnn i x _,vnn i x _,?_,vnn i x _,vnn i x _,vnn i x _,vnn i x _,?_,?_,
    fun d=> (dR_mul i x S d).2,dR_off i x S,?_,?_,?_,?_,f.ve_bound i x,?_,?_⟩
  · rw [vsplit i x S]
    exact le_add_of_nonneg_right (vnn i x _)
  · have:=f.vdiff i x hn;omega
  · have:=p.vPhi i x rel hn;omega
  · intro d l
    have:=vpole i x S p.ph_nz d l
    omega
  · intro u d a
    have:=vout i x S (by omega) a
    omega
  · intro d r
    have:=vparity i x S d
    have h:=vnn i x (D.gj 2)
    omega
  · intro d r
    have:=vparity i x S d
    omega
  · split <;> omega
  · intro n l a
    rw [if_pos (marked_site i x n l a)]

theorem noPanel [CharP F 2] [IsAlgClosed F] (i:K →+* F) (small:(tags47 D).card≤120000):
    False:=by
  obtain ⟨hn,jn,rel⟩:=p.wr_consequence (p.wr_zero i)
  obtain ⟨A,h⟩:=(derivative_eq_zero_iff_sq _).mp f.hflat
  obtain ⟨B,j⟩:=(derivative_eq_zero_iff_sq _).mp p.jd
  have an:A≠0:=by intro z;simp [h,z] at hn
  have bn:B≠0:=by intro z;simp [j,z] at jn
  have id:=p.hj
  rw [h,j,←pow_mul,←pow_mul] at id
  have pell:=congrArg (Polynomial.map i) id
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_add] at pell
  refine impossible i ((delta S).map i) ((loc (low D)).map i) ((loc (off S)).map i) (f.E.map i)
    ((D.gj 2).map i) (A.map i) (B.map i) (i f.μ) (marked47 i D)
    (mapN i an) (mapN i bn) (mapN i D.g2_ne_zero) (mapN i f.en) ((_root_.map_ne_zero i).mpr f.mn)
    pell (t:=cost D) (v:=D.n3) (T:=over47 S) ?_ ?_ ?_ ?_ ?_
    ((loc (Frame.triple49 D)).map i) (by rw [mapD47,Frame.triple_degree49])
    (fun x ht=> Frame.extra52 i x p A B an bn id ht)
    (fun z=> p.onSites i z A B h hn rel)
  · simp only [mapD47];exact f.cap
  · rw [mapD47];exact p.boundT
  · rw [mapD47];exact Int.ofNat_le.mpr (degABC D).1
  · simp only [mapD47]
    have d:=p.deg_H
    rw [h,natDegree_pow] at d
    omega
  · have less:(marked47 i D).card≤(tags47 D).card:=Finset.card_image_le
    exact less.trans small

end Panel

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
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

variable {D:KerD45Data}

attribute [local irreducible] Ndom
namespace Twin
section

theorem kc_num {d z n g u l a k b q cd s e j:ℤ}
    (d0:0≤ d) (n0:0≤ n) (n1:n≤1) (g0:0≤ g) (u0:0≤ u) (l0:0≤ l)
    (n2:n=l+u+g) (a0:0≤ a) (e0:0≤ e) (cd0:0≤ cd)
    (s0:0≤ s) (mark:n=1→l=0→1≤ a→1≤ s)
    (ve:2*a-2+n-4*g≤ e) (pell:4*d+4*u≤ a+e∨a+e=n+2*j)
    (z0:0≤ z) (q0:0≤ q)
    (ck:d+k≤a+l+b+cd) (kg:d+l+q-1≤ k)
    (bz:min (u+2*b) (4*d+3*u)≤q+z)
    (zz:min (4*d-2*g) q≤ z+u):
    2*d+2*u≤ z+2*s+2*e+2*l+2*cd:=by
  have step:n=0∧g=0∧l=0∧u=0∨n=1∧g=1∧l=0∧u=0 ∨
      n=1∧g=0∧l=1∧u=0∨n=1∧g=0∧l=0∧u=1:=by omega
  have sm:n≠1∨l≠0∨a=0∨1≤ s:=by
    by_cases v:n=1∧l=0∧a≥1
    · exact Or.inr (Or.inr (Or.inr (mark v.1 v.2.1 v.2.2)))
    · omega
  rcases step with v|v|v|v <;> rcases pell with h|h <;> omega

private theorem kg_num {t l v D u T e a h w z c r:ℤ}
    (cap:Caps t l v D u T e)
    (_ad:a≤ t)
    (ed:e≤2*a+t-2097156+2*(D+2*(l+u)+T))
    (cd:c+D+2*u+T+5≤2*t+2*l) (rd:r≤ c)
    (hd:1048576≤ h) (hs:h≤ D+2*u+2*t+2*l)
    (wd:2*w≤ t+2*l+e)
    (zd:D+2*u+2*v≤ z+2*120000+2*e+2*l+2*r)
    (wz:2*w+D+2*c=2*(a+l+u+z+r)):False:=by
  rcases cap with ⟨_,_,_,_,_,_,_,_,_,_⟩
  omega

variable {S:KerD45Syzygy D} (f:Twin S)
include f

theorem Hhigh:1048576≤ f.H.natDegree:=by
  have b:Ndom*f.J^2=C f.μ*D.gj 2*f.E-f.H^2:=by rw [f.Hsq,add_sub_cancel_left]
  have v:=natDegree_sub_le (C f.μ*D.gj 2*f.E) (f.H^2)
  rw [←b,natDegree_mul ndomN (pow_ne_zero _ f.Jn),natDegree_pow,natDegree_pow,locator_degree,
    natDegree_mul (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
    natDegree_mul (C_ne_zero.mpr f.mn) D.g2_ne_zero,natDegree_C] at v
  have c:=f.cap
  rcases c with ⟨_,_,_,_,_,_,_,_,_,_⟩
  have a:=(degABC D).1
  omega

theorem smallW:2*f.W.natDegree≤cost D+2*(loc (low D)).natDegree+f.E.natDegree:=by
  have eq:f.W^2=C f.μ*(f.m*f.E).derivative:=by
    apply mul_left_cancel₀ (pow_ne_zero 2 D.g2_ne_zero)
    rw [←mul_pow,←f.PW,f.Psq]
    ring
  have d:=congrArg natDegree eq
  rw [natDegree_pow] at d
  have v:=natDegree_mul_le (p:=C f.μ) (q:=(f.m*f.E).derivative)
  rw [natDegree_C] at v
  have a:=prodD47 f.m f.E
  have m:=f.deg_m
  omega

theorem endDeg (nz:f.C0.derivative≠0)
    (hk:C f.γ*f.H=loc (off S)^2*delta S*f.K0)
    (wz:f.Δ*f.C0*f.W=C f.γ*D.gj 2*loc (low D)*loc (off S)*f.Z0*f.C0.derivative)
    (zd:(delta S).natDegree+2*(loc (off S)).natDegree+2*D.n3≤ f.Z0.natDegree+2*120000+
      2*f.E.natDegree+2*(loc (low D)).natDegree+2*f.C0.derivative.natDegree):False:=by
  have ln:=loc_nonzero (low D)
  have onz:=loc_nonzero (off S)
  have h:=congrArg natDegree hk
  have kn:f.K0≠0:=by
    intro w
    rw [w,mul_zero] at hk
    exact mul_ne_zero f.γn f.Hn hk
  rw [natDegree_mul f.γn f.Hn,natDegree_C,
    natDegree_mul (mul_ne_zero (pow_ne_zero _ onz) (delta_nonzero _)) kn,
    natDegree_mul (pow_ne_zero _ onz) (delta_nonzero _),natDegree_pow] at h
  have an:=mul_ne_zero f.γn D.g2_ne_zero
  have la:=mul_ne_zero an ln
  have oa:=mul_ne_zero la onz
  have za:=mul_ne_zero oa f.zn
  have wn:f.W≠0:=by
    intro w
    rw [w,mul_zero] at wz
    exact mul_ne_zero za nz wz.symm
  have eq:=congrArg natDegree wz
  rw [natDegree_mul (mul_ne_zero f.dn f.cn) wn,natDegree_mul f.dn f.cn,
    natDegree_mul za nz,natDegree_mul oa f.zn,natDegree_mul la onz,natDegree_mul an ln,
    natDegree_mul f.γn D.g2_ne_zero,natDegree_C] at eq
  have d:=congrArg natDegree f.dd
  rw [natDegree_pow] at d
  have a:=(degABC D).1
  have c:=f.cd
  have r:=natDegree_derivative_le f.C0
  have hi:=f.Hhigh
  have dg:=f.deg_g
  have dk:=f.degK0
  have dw:=f.smallW
  exact kg_num (h:=f.H.natDegree) (c:=f.C0.natDegree) (r:=f.C0.derivative.natDegree)
    (z:=f.Z0.natDegree) (w:=f.W.natDegree) (a:=(D.gj 2).natDegree)
    f.cap (by omega) f.slack (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
end
section
variable {S:KerD45Syzygy D} (f:Twin S) {F:Type*} [Field F] (i:K →+* F) (x:F)
include f

theorem ve_bound [CharP F 2]:
    2*v4 i x (D.gj 2)-2+v4 i x Ndom-4*(v4 i x Ndom-v4 i x (loc (off S))-v4 i x (loc (low D))) ≤
      v4 i x f.E:=by
  have eq:=f.oe
  have nz:=mul_ne_zero (pow_ne_zero 4 (loc_nonzero (highPlaneSites S))) f.en
  let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
  have vn:At4 i x J (v4 i x Ndom):=by
    intro n
    exact vdvd i x n (dvd_mul_right _ _)
  have e:At4 i x (OpSite S f.κ) (2*v4 i x (D.gj 2)-2+v4 i x Ndom):=by
    intro n
    have jn:J≠0:=by
      change op (D.gj 2) f.κ J ≠0 at n
      intro z;simp [z,op] at n
    exact (add_le_add_right (vn jn) _).trans (vop i x (D.gj 2) f.κ J n)
  rw [eq] at e
  have b:=e nz
  rw [vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at b
  have locs:=vsplit i x S
  omega

theorem k_pell (hk:C f.γ*f.H=loc (off S)^2*delta S*f.K0):
    4*v4 i x f.Δ+4*v4 i x (loc (off S))≤v4 i x (D.gj 2)+v4 i x f.E ∨
    v4 i x (D.gj 2)+v4 i x f.E=v4 i x Ndom+2*v4 i x f.J:=by
  have kn:f.K0≠0:=by
    intro w
    rw [w,mul_zero] at hk
    exact mul_ne_zero f.γn f.Hn hk
  have h:=congrArg (v4 i x) hk
  rw [vmul i x f.γn f.Hn,vconst,
    vmul i x (mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) (delta_nonzero _)) kn,
    vmul i x (pow_ne_zero _ (loc_nonzero _)) (delta_nonzero _),vpow i x (loc_nonzero _),
    f.vΔ] at h
  have t:=vtri i x (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en)
    (pow_ne_zero 2 f.Hn) (mul_ne_zero ndomN (pow_ne_zero 2 f.Jn)) f.Hsq
  rw [vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
    vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,vpow i x f.Hn,
    vmul i x ndomN (pow_ne_zero _ f.Jn),vpow i x f.Jn] at t
  have k:=vnn i x f.K0
  by_cases b:v4 i x (f.H)*2=v4 i x Ndom+2*v4 i x f.J
  · omega
  · have:=t.2 (by omega)
    omega

theorem kprice (nz:f.C0.derivative≠0)
    (kc:f.Δ*f.C0*f.K0=C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative):
    v4 i x f.Δ+v4 i x f.K0≤v4 i x (D.gj 2)+v4 i x (loc (low D))+v4 i x f.B+
      v4 i x f.C0.derivative:=by
  have am:=mul_ne_zero f.γn D.g2_ne_zero
  have lom:=mul_ne_zero am (loc_nonzero (low D))
  have kn:f.K0≠0:=by
    intro w;rw [w,mul_zero] at kc
    exact mul_ne_zero (mul_ne_zero lom f.Bn) nz kc.symm
  have h:=congrArg (v4 i x) kc
  rw [vmul i x (mul_ne_zero f.dn f.cn) kn,vmul i x f.dn f.cn,
    vmul i x (mul_ne_zero lom f.Bn) nz,vmul i x lom f.Bn,vmul i x am (loc_nonzero _),
    vmul i x f.γn D.g2_ne_zero,vconst] at h
  have c:=vnn i x f.C0
  omega

theorem zb_cost:
    min (v4 i x (loc (off S))+2*v4 i x f.B) (4*v4 i x f.Δ+3*v4 i x (loc (off S))) ≤
      v4 i x f.q1+v4 i x f.Z0:=by
  have eq:f.q1*f.Z0=loc (off S)*f.B^2+(delta S)^2*loc (off S)^3*f.C0:=by
    rw [f.bz,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have od:=loc_nonzero (off S)
  have dn:=pow_ne_zero 2 (delta_nonzero S)
  have onz:=pow_ne_zero 3 od
  have v:=(vtri i x (mul_ne_zero f.q1n f.zn) (mul_ne_zero od (pow_ne_zero _ f.Bn))
    (mul_ne_zero (mul_ne_zero dn onz) f.cn) eq).1
  rw [vmul i x f.q1n f.zn,vmul i x od (pow_ne_zero _ f.Bn),vpow i x f.Bn,
    vmul i x (mul_ne_zero dn onz) f.cn,vmul i x dn onz,vpow i x (delta_nonzero S),
    vpow i x od,f.vΔ] at v
  have c:=vnn i x f.C0
  omega

theorem endLocal [CharP F 2] (nz:f.C0.derivative≠0)
    (hk:C f.γ*f.H=loc (off S)^2*delta S*f.K0)
    (kc:f.Δ*f.C0*f.K0=C f.γ*D.gj 2*loc (low D)*f.B*f.C0.derivative):
    v4 i x (delta S)+2*v4 i x (loc (off S))≤ v4 i x f.Z0+2*(if x∈marked47 i D then 1 else 0)+
      2*v4 i x f.E+2*v4 i x (loc (low D))+2*v4 i x f.C0.derivative:=by
  rw [f.vΔ]
  refine kc_num (k:=v4 i x f.K0) (b:=v4 i x f.B) (q:=v4 i x f.q1) (a:=v4 i x (D.gj 2))
    (g:=v4 i x (loc (highPlaneSites S))) (j:=v4 i x f.J) (n:=v4 i x Ndom)
    (vnn i x _) (vnn i x _) (vnode i x) (vnn i x _) (vnn i x _) (vnn i x _)
    (vsplit i x S) (vnn i x _) (vnn i x _) (vnn i x _) ?_ ?_ ?_
    (f.k_pell i x hk) (vnn i x _) (vnn i x _) (f.kprice i x nz kc) ?_ (f.zb_cost i x) (f.vz i x)
  · split <;> omega
  · intro n l a
    rw [ite_eq_left (marked_site i x n l a)]
  · have v:=f.ve_bound i x
    have:=vsplit i x S
    omega
  · have kn:f.K0≠0:=by
      intro w;rw [w,mul_zero] at hk
      exact mul_ne_zero f.γn f.Hn hk
    rw [K0,Q,f.qd] at kn ⊢
    exact ((a40 i x _).mul (((a4 i x _).mul (a4 i x _)).mul (a4 i x _))).deriv.weaken (by omega) kn
end
end Twin
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
