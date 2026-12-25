import ProximityPrize.SubmissionBinaryLower.GroupOfCrossCompanionPayer6432
set_option linter.all false



set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem
def testBox49 (s J T H i:ℕ):=box (s+2*i) (J+5*i) (T+i*H)
def auxBox49 (s J T H d i:ℕ):=box (s+2*i) (J+5*i-d) (T+i*H-H)
end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSystem
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport
open Polynomial P64Found B6402ExceptionalSystem
set_option maxHeartbeats 1200000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
variable {U:Type*} [AddCommGroup U] [Module K U]
theorem covered49 (F:(Fibre K)[X]) (a L:Fibre K)
  (g:U →ₗ[K] (Fibre K)[X]) (Q:ℕ→U →ₗ[K] Fibre K) (u:U)
  (mR J T H d b:ℕ) (hT:H≤ T) (hd:d≤ J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,Bounds ((g u).coeff j) (mR+2*j) J T)
  (hQ: ∀ i< b,Bounds (Q i u) (mR+2*i) (J+5*i-d) (T+i*H-H)):
  ∀ i< b,errorTerm F a L g Q i u∈supp (testBox49 mR J T H i):=by
 have step (i:ℕ) (hi:i≤ b) (j:ℕ):
   Bounds ((layer F a g Q i u).coeff j) (mR+2*(i+j)) (J+5*i) (T+i*H):=by
  induction i generalizing j with
  | zero=> simpa [layer] using hG j
  | succ i ih=>
   have ha':=ha.mul (ih (by omega) (j+1))
   have hf':=(hF j).mul (hQ i (by omega))
   change Bounds (((C a*(layer F a g Q i u)-F*C (Q i u)).divX).coeff j) _ _ _
   rw[coeff_divX,coeff_sub,coeff_C_mul,coeff_mul_C]
   apply (ha'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)).sub
   apply hf'.mono (by omega) (by omega) (by rw[Nat.succ_mul];omega)
 intro i hi
 apply (in_box _ _ _ _).mpr
 have one:=step i hi.le 0
 have two:=hL.mul (hQ i hi)
 change Bounds (((layer F a g Q i u).coeff 0)-L*(Q i u)) _ _ _
 apply (one.mono (by omega) le_rfl le_rfl).sub
 exact two.mono (by omega) (by omega) (by omega)
end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalSupport
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalInterpolation
open Polynomial P64Found B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402ExceptionalFibres
open scoped BigOperators
set_option maxHeartbeats 1800000
variable {K:Type*} [Field K]
noncomputable local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
noncomputable local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
abbrev ACols49 (K:Type*) (s J T H d b:ℕ):=B6402ExceptionalSystem.Aux K b (auxBox49 s J T H d)
abbrev Eqs49 (K:Type*) (s J T H b:ℕ):=B6402ExceptionalSystem.Aux K b (testBox49 s J T H)
variable {U:Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b:ℕ}
noncomputable def quotient49 (i:ℕ):(U × ACols49 K s J T H d b) →ₗ[K] Fibre K:=
 if hi:i< b then
  (comb3 (auxBox49 s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩:Fin b)).comp (LinearMap.snd K _ _))
 else 0
noncomputable def tests49 (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X]):
  (U × ACols49 K s J T H d b) →ₗ[K] Eqs49 K s J T H b:=
 equations F a L (g.comp (LinearMap.fst K _ _)) quotient49 b (testBox49 s J T H)
theorem quotient_bounds49 (u:U × ACols49 K s J T H d b) (i:ℕ) (hi:i< b):
  Bounds (quotient49 i u) (s+2*i) (J+5*i-d) (T+i*H-H):=by
 apply (in_box _ _ _ _).mp
 rw[quotient49,dite_eq_left hi]
 change comb3 (auxBox49 s J T H d i) (u.2 ⟨i,hi⟩)∈supp (auxBox49 s J T H d i)
 exact comb3_mem_supp _ _
theorem detects49 (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X])
  (v:U × ACols49 K s J T H d b) (hH:H≤ T) (hd:d≤ J)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:tests49 F a L g v=0):remainderConditions F a L b (g v.1):=
 by
  let gg:=g.comp (LinearMap.fst K U (ACols49 K s J T H d b))
  let qq:=quotient49 (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov:=covered49 F a L gg qq v s J T H d b hH hd hF ha hL hG (quotient_bounds49 v)
  exact kernel_remainder F a L gg qq b (testBox49 s J T H) v cov zero
theorem unique_aux49 (F:(Fibre K)[X]) (a L:Fibre K) (g:U →ₗ[K] (Fibre K)[X])
  (v:U × ACols49 K s J T H d b) (hH:H≤ T) (hd:d≤ J) (hLne:L≠0)
  (hF: ∀ j,Bounds (F.coeff (j+1)) (2*(j+1)) 5 H)
  (ha:Bounds a 0 5 0) (hL:Bounds L 0 d H)
  (hG: ∀ j,Bounds ((g v.1).coeff j) (s+2*j) J T)
  (zero:tests49 F a L g v=0) (hg:g v.1=0):v.2=0:=by
 funext i c
 let gg:=g.comp (LinearMap.fst K U (ACols49 K s J T H d b))
 let qq:=quotient49 (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
 have cov:=covered49 F a L gg qq v s J T H d b hH hd hF ha hL hG (quotient_bounds49 v)
 have hz:=zero_quotients F a L hLne gg qq b (testBox49 s J T H) v cov zero hg i.val i.isLt
 have hq:comb3 (auxBox49 s J T H d i) (v.2 i)=0:=by
  simpa only [qq,quotient49,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
 have eq:=congrArg (extr3 (auxBox49 s J T H d i)) hq
 rw[extr3_comb3,map_zero] at eq
 exact congrFun eq c
end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalInterpolation
namespace ProximityPrize.SubmissionBinaryLower.B6402LocalInput
open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402ExceptionalInterpolation B6402LocalSupport
set_option maxHeartbeats 1500000
variable {K:Type*} [Field K] [CharP K 2]
theorem shifted_source49 {w W s q T:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:Global K w W s q T) (j:ℕ):
  Bounds ((localSource x y u).coeff j) (s+2*j) (W/(w-1)) T:=by
 have h:=B6402LocalSupport.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega:0< w) (decode (width q T) u)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) u e≠0):
   (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=decode_with_grade (fun e:KerDIdx w W s=> q*grade e.1) T u e hn
  change (decode (width q T) u e).natDegree+q*grade e.1≤ T at hg
  have he:2*e.1.2.2.1+e.1.2.1≤ grade e.1:=by unfold grade;omega
  have:=Nat.mul_le_mul_left q he;omega
 have wy (e:KerDIdx w W s) (_:decode (width q T) u e≠0):2*e.1.2.2.1+e.1.2.1≤ W/(w-1):=by
  have hh:=B6402Moments.global_grade_le w W s hw e
  unfold grade at hh;omega
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.B6402LocalInput
namespace ProximityPrize.SubmissionBinaryLower.B6407GradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402MixedDegree B6402ExceptionalSupport B6402ExceptionalInterpolation B6407HomogeneousShear
open B6402ExceptionalSystem
open scoped BigOperators
variable {K:Type} [Field K] [CharP K 2]
theorem shifted_graded_native49 {a:K[X][X]} (an:a≠0) (ab:(line a a.derivative).IsPrimitive)
  {w W s q T J:ℕ} (hw:1< w) (x:K) (y:K[X]) (hy:y.natDegree≤ q)
  (u:GradedSlots w W s q T J a.natDegree (seedDegree a)→ K) (j:ℕ):
  Bounds ((localSource x y (gradedNative a w W s q T J u)).coeff j) (s+2*j) (J+s) T:=by
 let v:=gradedNative a w W s q T J u
 have hw0:0< w:=by omega
 have h:=B6402LocalSupport.sum (J:=J+s) (T:=T) x y q hy hw0 (decode (width q T) v)
 have wt (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   (decode (width q T) v e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T:=by
  have hg:=decode_with_grade (fun e:KerDIdx w W s=> q*B6402SeedCoordinates.grade e.1) T v e hn
  change (decode (width q T) v e).natDegree+q*B6402SeedCoordinates.grade e.1≤ T at hg
  have le:=Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
  unfold B6402SeedCoordinates.grade at hg
  omega
 have wy (e:KerDIdx w W s) (hn:decode (width q T) v e≠0):
   2*e.1.2.2.1+e.1.2.1≤ J+s:=by
  have identity:coord (gradedSource a w W s q T J u) e=decode (width q T) v e:=by
   rw[←reconstructed_native an ab w W s q T J hw u]
   change coord (∑ e',cC (decode (width q T) v e')*kerDBasisPoly e'.1) e=_
   exact coord_sum hw0 _ _
  by_contra! he
  apply hn
  rw[←identity]
  unfold coord
  rw[graded_ordinate_zero a w W s q T J hw0 u _ _ he,coeff_zero]
 exact (h wt wy j).mono (by omega) le_rfl le_rfl
end ProximityPrize.SubmissionBinaryLower.B6407GradedShear
section
set_option maxHeartbeats 650000
namespace ProximityPrize.SubmissionBinaryLower.B6402LocalInput.Sharp
open Polynomial P64Found P64LineOrder B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402MixedDegree
noncomputable section
variable {K:Type*} [Field K] [CharP K 2]
local instance:CommRing (Polynomial K):=AddMonoidAlgebra.commRing
local instance:CommRing (Polynomial (Polynomial K)):=AddMonoidAlgebra.commRing
local instance:CommRing (Fibre K):=AddMonoidAlgebra.commRing
local instance:CommRing ((Fibre K)[X]):=AddMonoidAlgebra.commRing
local notation (priority := high) "X" => Polynomial.X
local notation "A" => Polynomial K
local notation "U" => LocalPoly (Polynomial K)
def Paid (p:U):Prop:= ∀ j,WtLE 1 0 0 j (p.coeff j)
lemma Paid.add {p q:U} (a:Paid p) (b:Paid q):Paid (p+q):=by
 intro j u v l h
 rw[coeff_add,c3_add] at h
 by_cases z:c3 (p.coeff j) u v l=0
 ·rw[z,zero_add] at h;exact b j u v l h
 exact a j u v l z
lemma Paid.mul {p q:U} (a:Paid p) (b:Paid q):Paid (p*q):=by
 intro j u v l h
 rw[coeff_mul,c3_sum] at h
 by_contra ht
 apply h
 apply Finset.sum_eq_zero
 intro r hr
 have ht':=Finset.HasAntidiagonal.mem_antidiagonal.mp hr
 by_contra hn
 exact ht (((a r.1).mul (b r.2) u v l hn).trans ht'.le)
lemma paidC (a:A):Paid (locC a):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:v=0<;>simp[locC,c3,coeff_C,hj,hv,hz]
lemma paidW:Paid (locW:U):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:j=0<;>by_cases hv:1=v<;>simp[locW,c3,coeff_C,coeff_X,coeff_one,hj,hv,hz]
lemma paidX:Paid (X:U):=by
 intro j u v l h
 by_cases hz:u=0
 ·simp[hz]
 exfalso
 apply h
 by_cases hj:1=j<;>by_cases hv:v=0<;>simp[c3,coeff_one,coeff_X,hj,hv,hz]
lemma paidXR:Paid (X*locR:U):=by
 intro j u v l h
 have eq:(X*locR:U).coeff j=if j=1 then C X else 0:=by
  rw[mul_comm];exact coeff_C_mul_X _ _
 rw[eq] at h
 split_ifs at h with hj
 ·by_cases hv:v=0
  ·by_cases hu:1=u
   ·simp[hj,←hu]
   simp[c3,coeff_C,coeff_X,hv,hu] at h
  simp[c3,coeff_C,hv] at h
 simp[c3] at h
lemma Paid.pow {p:U} (a:Paid p) (n:ℕ):Paid (p^n):=by
 induction n with
 | zero=> simpa [locC] using paidC (1:A)
 | succ n ih=> rw[pow_succ];exact ih.mul a
lemma paid_poly {R:Type*} [CommRing R] (f:R →+* U) (x:U)
  (h: ∀u,Paid (f u)) (hx:Paid x) (g:R[X]):
  Paid (eval₂RingHom f x g):=by
 induction g using Polynomial.induction_on with
 | C a=> simpa using h a
 | add p q hp hq=> rw[map_add];exact hp.add hq
 | monomial n a _=>
  rw[map_mul,map_pow]
  simpa using (h a).mul (hx.pow (n+1))
def bi (x:K) (y:A):BiPoly A →+* U:=
 eval₂RingHom (eval₂RingHom ((C.comp C).comp C) (locC (C x)+X)) (locC y+locW+X*locR)
def contact (x:K) (y:A):ContactPoly A →+* U:=
 eval₂RingHom (bi x y) locR
lemma paid_bi (x:K) (y:A) (p:BiPoly A):Paid (bi x y p):=by
 unfold bi
 apply paid_poly
 ·intro u
  apply paid_poly
  ·intro v
   exact paidC v
  exact (paidC (C x)).add paidX
 exact ((paidC y).add paidW).add paidXR
lemma paid_contact (x:K) (y:A) (F:ContactPoly A)
  (slope:F.natDegree=1) (bad:evalXAt (F.coeff 1) x=0):
  Paid (contact x y F):=by
 have div:C (X-C (C x))∣F.coeff 1:=by
  rw[C_dvd_iff_dvd_coeff]
  intro k
  apply Polynomial.dvd_iff_isRoot.mpr
  have hh:=congrArg (fun p:Polynomial A=> p.coeff k) bad
  simpa [evalXAt,coeff_map,IsRoot.def] using hh
 obtain ⟨p,hp⟩:=div
 have cv:bi x y (C (X-C (C x)))=X:=by
  simp[bi,locC]
 have eq:contact x y F=bi x y (F.coeff 0)+bi x y p*(X*locR):=by
  unfold contact
  rw[coe_eval₂RingHom,Polynomial.eval₂_eq_sum_range' _ (show F.natDegree<2 by omega)]
  simp only[Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one]
  rw[hp,map_mul,cv]
  ring
 rw[eq]
 exact (paid_bi _ _ _).add ((paid_bi _ _ _).mul paidXR)
lemma expand_basis (x:K) (y:A) (e:ℕ×ℕ×ℕ×ℕ):
  expand (Fibre K) 2 (kerDLocalPoly (C x) y e)=contact x y (kerDBasisPoly e):=by
 have xc:contact x y cX=locC (C x)+X:=by simp[contact,bi,cX]
 have yc:contact x y cY=locC y+locW+X*locR:=by simp[contact,bi,cY]
 have rc:contact x y cR=locR:=by simp[contact,cR]
 have twice:(2:U)=0:=CharP.cast_eq_zero _ 2
 have h1:contact x y (cY+cX*cR)=locC y+locC (C x)*locR+locW:=by
  rw[map_add,map_mul,yc,xc,rc,add_mul]
  calc
   _=locC y+locC (C x)*locR+locW+2*(X*locR):=by ring
   _=_:=by rw[twice,zero_mul,add_zero]
 have h2:contact x y (cX^2)=locC (C x^2)+X^2:=by
  rw[map_pow,xc,add_sq,twice,zero_mul,zero_mul,add_zero]
  simp[locC]
 have h3:contact x y (cY^2)=locC (y^2)+(locW^2+X^2*locR^2):=by
  rw[map_pow,yc,add_sq,twice,zero_mul,zero_mul,add_zero,add_sq,twice,
   zero_mul,zero_mul,add_zero,mul_pow,add_assoc]
  simp[locC]
 unfold kerDBasisPoly kerDLocalPoly
 conv_rhs=> rw[map_mul,map_mul,map_mul,map_pow,rc,map_pow,h1,map_pow,h2,map_pow,h3]
 simp only[localU,locT,locR,locW,locC,map_add,map_mul,map_pow,expand_C,expand_X]
lemma expanded {w WF:ℕ} (x:K) (y:A) (fc:KerDIdx w WF 1→ A):
  expand (Fibre K) 2 (localized x y fc)=contact x y (∑ e,cC (fc e)*kerDBasisPoly e.1):=by
 unfold localized
 rw[map_sum,map_sum]
 apply Finset.sum_congr rfl
 intro e _
 rw[map_mul,map_mul,expand_basis]
 simp[locC,cC,contact,bi]
theorem shifted_factor49 {w WF q H:ℕ} (hw:0< w) (x:K) (y:A) (hy:y.natDegree≤ q)
  (fc:KerDIdx w WF 1→A) (F:ContactPoly A)
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (ordeg:∀i,(F.coeff i).natDegree≤5) (slope:F.natDegree=1)
  (bad:evalXAt (F.coeff 1) x=0) (j:ℕ):
  Bounds ((localized x y fc).coeff (j+1)) (2*(j+1)) 5 H:=by
 have h:=shifted_factor hw x y hy fc F heq height ordeg j
 refine ⟨?_,h.ordinate,h.seed⟩
 have hh:=paid_contact x y F slope bad (2*(j+1))
 rw[heq,←expanded,coeff_expand_mul' (by decide:0<2)] at hh
 exact hh
end
end ProximityPrize.SubmissionBinaryLower.B6402LocalInput.Sharp
end
namespace ProximityPrize.SubmissionBinaryLower.B6407MixedGradedShear
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
section
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402PrimarySystem
open B6402QuotientDimension B6402ExceptionalSupport
open B6402ExceptionalSystem hiding Aux
open B6402ExceptionalInterpolation B6402ExceptionalFibres B6402LocalInput B6402JointMissSystem
open P64LineOrder B6402InterpolationPrice B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open B6407TotalDegree (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
abbrev ExceptionalColumns49 (B:Type*) (s JB T H:ℕ) (depth degree:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(auxBox49 s JB T H (degree i) j.val)
abbrev ExceptionalRows49 (B:Type*) (s JB T H:ℕ) (depth:B→ℕ) :=
 Σ i:B,Σ j:Fin (depth i),↥(testBox49 s JB T H j.val)
theorem interpolate_with_regular_depths49 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth regularPrimary:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ExceptionalRows49 B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns49 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)→ K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns49 B s JB T H exceptionalDepth db→ K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V) :=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows : ((U×V)×C)→ₗ[K]((r : R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K) :=
  LinearMap.pi (fun i =>
   (B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i : B) : C→ₗ[K] ACols49 K s JB T H (db i) (exceptionalDepth i) :=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i : B) : ((U×V)×C)→ₗ[K] Eqs49 K s JB T H (exceptionalDepth i) :=
  (B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows : ((U×V)×C)→ₗ[K](ExceptionalRows49 B s JB T H exceptionalDepth→ K) :=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (2*(j+1)) 5 H :=
  B6402LocalInput.Sharp.shifted_factor49 (by omega) _ _ (hy (bad r)) fc F heq height fdeg slope (bad0 r) j
 have unique:∀ u,rows u=0 → out u=0 → u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0 :=
   congrArg Prod.fst eq
  change u=0 at eu
  have uu:gradedNative d w W s q T J u=0:=by rw[eu,map_zero]
  have vz:v=0:=zero_aux primaryOrder orders x y fc hw0 hs hH hy hfc ord exactOrd
   (gradedNative d w W s q T J u,v) p uu
  have ez:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) eq
  have zz:z=0:=by
   funext ⟨i,j,t⟩
   let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
   have e:sourceRead ((u,v),z)=0:=uu
   have et:=bz ((u,v),z) ez i
   change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+2*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=B6402ExceptionalInterpolation.unique_aux49 (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
   Module.finrank K (Rows K primaryOrder s q T ×
    (((r:R)→ B6402RegularSystem.Tests (regularPrimary r) s (regularDepth r) J (T+s*H)→ K)×(ExceptionalRows49 B s JB T H exceptionalDepth→ K)))+
    Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
     (J-4) d.natDegree (seedDegree d)→ K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=gradedBad_inj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=exists_outside_bad rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=graded_proper dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(gradedSource_bounds dn dp w W s q T J hw u).2.2.2.2
 have r:=reconstructed_native dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact kernel_contact primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:B6402RegularSystem.equations F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0 :=
   congrFun er i
  exact B6402RegularSystem.tests_zero F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change B6402ExceptionalInterpolation.tests49 (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+2*j) JB T:=by
   rcases hJB with h | h
   ·exact (shifted_source49 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (shifted_graded_native49 dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact B6402ExceptionalInterpolation.detects49 (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
theorem interpolate_with_support49 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I→ K) (y:I→ K[X]) (hy:∀ i,(y i).natDegree≤ q)
  (orders primaryOrder:I→ℕ) (reg:R→ I) (bad:B→ I) (regularDepth:R→ℕ) (exceptionalDepth:B→ℕ)
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (hirrK:Irreducible (liftCRat F))
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (fdeg:∀ j,(F.coeff j).natDegree≤5)
  (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
  (exactOrd:∀ i,∃ a b,a+b=orders i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (a L:B→ Fibre K) (db:B→ℕ)
  (hd:∀ i,db i≤ JB) (hLne:∀ i,L i≠0)
  (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
  (bad0:∀j,evalXAt (F.coeff 1) (x (bad j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
    (∑ r,Fintype.card (B6402RegularSystem.Tests (primaryOrder (reg r)) s (regularDepth r) J (T+s*H)))+
    Fintype.card (ExceptionalRows49 B s JB T H exceptionalDepth)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns49 B s JB T H exceptionalDepth db)) :
  ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
   resultant F (source q T u) 1 s≠0∧(changedOrdinate (shearRatio d) (source q T u)).natDegree≤ J ∧
   (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
    localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i)) ∧
   (∀ r:R,∀ l< regularDepth r,∀ j,2*primaryOrder (reg r)+3*s≤2*l+j → j≤ J+4*s →
    ((B6402RegularSystem.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0) ∧
   (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
    (localSource (x (bad r)) (y (bad r)) u)) :=
 interpolate_with_regular_depths49 hw hs hH hJB x y hy orders primaryOrder reg bad regularDepth
  (fun r => primaryOrder (reg r)) exceptionalDepth fc F heq height hirr slope inv hirrK d dn dp
  cap fdeg ord exactOrd a L db hd hLne ha hL bad0 surplus
end
section
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402RegularSystem B6402FibreSlice
open B6402ExceptionalSystem B6402ExceptionalFibres B6402ExceptionalSupport P64LineOrder BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open B6407GradedShear B6407HomogeneousShear B6407ScaledShearPullback
open P64Caps.Weighted B6402LocatorDivision B6402LocatorOrder
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem generic_power49 (n:ℕ) (h:n≤5):
  Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:B6402LocalSupport.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  B6402LocalSupport.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[←map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem interpolate_cleared49 {w W WF s q T H J JB:ℕ}
  (hw:1< w) (hs:1≤ s) (hH:H≤ T) (hJB:W/(w-1)≤ JB∨J+s≤ JB)
  (x:I↪K) (y:I→ K[X]) (reg:R→ I) (ex:E→ I)
  (regularSites:Finset I) (depth:ℕ)
  (k m b:I→ℕ) (br:R→ℕ) (be er:E→ℕ)
  (cover: ∀ i∈regularSites,∃ r,reg r=i∧br r=depth)
  (mark: ∀ i,b i≠0 →
   (∃ r:R,reg r=i∧br r=b i)∨(∃ r:E,ex r=i∧be r=b i))
  (fc:KerDIdx w WF 1→ K[X]) (F:ContactPoly (Polynomial K))
  (heq:F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height:mixed q F≤ H)
  (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
  (fweight:wdeg w F≤ WF) (hwf:w-1≤ WF)
  (quartic:(F.coeff 1).natDegree=4)
  (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
  (fdeg: ∀ j,(F.coeff j).natDegree≤5)
  (hirrK:Irreducible (liftCRat F))
  (exactOrd: ∀ i,∃ a b,a+b=k i∧twCoeff (localized (x i) (y i) fc) a b≠0)
  (hy: ∀ i,(y i).natDegree≤ q)
  (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
  (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
  (kreg: ∀ r,k (reg r)=2)
  (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
  (L:E→ Fibre K) (db:E→ℕ)
  (hd: ∀ i,db i≤ JB) (hLne: ∀ i,L i≠0)
  (er5: ∀ i,er i≤5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
  (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
   (X:Fibre K)^(er r)*L r)
  (bad0: ∀j,evalXAt (F.coeff 1) (x (ex j))=0)
  (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
    (∑ r:R,Fintype.card (B6402RegularSystem.Tests (m (reg r)) s (br r) J (T+s*H)))+
    Fintype.card (ExceptionalRows49 E s JB T H be)+
    Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
   Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
    (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
    Fintype.card (ExceptionalColumns49 E s JB T H be db)):
  ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0∧Q'.natDegree≤ J+4*s ∧
   excluded.card≤ Fintype.card R*H ∧
   (∀ j a,((Q'.coeff j).coeff a).natDegree≤ T+s*H) ∧
   weightedSupportDegree Q' w+2*depth*regularSites.card≤ W+s*(WF-(w-1)) ∧
   (∀ i,resultantOrder (m i) (k i) s≤
    lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0)) ∧
   ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree≤ w→evalContact (evalZContact F z) P=0 →
    (∀ i,i∈fits↔P.eval (x i)=(y i).eval z) →
    W<(∑ i,if i∈fits then 2*m i else 2*b i) →
    BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=interpolate_with_support49 hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> generic_power49 (er i) (er5 i)) hL bad0 surplus
 have gs:=(source_bounds ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree≤ J+4*s:=
  B6407GradedShear.native_resultant_cap (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact cleared_from_solution hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
