import ProximityPrize.SubmissionBinaryLower.FourthAbLift49
import ProximityPrize.SubmissionBinaryLower.AbPencil60




set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} {s:f.Span47}
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r}
namespace Batch
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
variable {U:Finset K}
theorem six_labels60 (sz:6≤U.card):
  ∃w:Fin 6→K,Function.Injective w∧∀j,w j∈U:=by
 obtain ⟨w⟩:=Function.Embedding.nonempty_of_card_le
  (show Fintype.card (Fin 6)≤Fintype.card ↥U by simpa using sz)
 exact ⟨_,Subtype.val_injective.comp w.injective,fun j=>(w j).prop⟩
open Six47
theorem poly60 (miss:b.Missed63) (hq:q=1∨q=2) (su:U⊆l.V) (sz:6≤U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃R u v k:K[X],R≠0∧∀z∈U,R*(b.m z*p.BB z)=l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4):=by
 obtain ⟨w,inj,hw⟩:=six_labels60 sz
 let x (j:Fin 6):=C ((w j)^q)
 let d (j:Fin 6):=l.L (w j)
 let m (j:Fin 6):=b.m (w j)*p.BB (w j)
 let c:=co x d m
 have dist:∀i j,i≠j→IsUnit (Six47.sq x i-Six47.sq x j):=by
  intro i j ne
  have ij:pick i≠pick j:=fun e=>ne (Fin.ext (congrArg (fun z:Fin 6=>z.val) e))
  exact zc47_unit hq (inj.ne ij)
 refine ⟨pivot x d,c 1,c 2,c 3,mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _=>
  pow_ne_zero _ (l.ln (su (hw (pick j))))) (unit_vander _ dist).ne_zero,?_⟩
 intro z hz
 let r:Fin 4→K:=![z,w 0,w 1,w 2]
 have hr (j:Fin 4):r j∈U:=by fin_cases j<;>simp[r,hz,hw]
 have eq:=l.orth_std miss r (fun j=>su (hr j)) (fun j k=>same _ (hr j) _ (hr k))
 have a:l.hit60 r (fun j=>C ((r j)^q)^4)=0:=eq.bb
 rw[hitEq60] at a
 let y:Fin 4→K[X]:=![b.m z*p.BB z,l.L z^2,C (z^q)^2*l.L z^2,C (z^q)^4*l.L z^2]
 have ma:(table x d m).updateRow 0 y=Matrix.of fun j:Fin 4=>
   ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.col60 r (fun j=>C ((r j)^q)^4) j]:=by
  ext j h:2
  fin_cases j<;>simp[r,table,y,Six47.vec,Rz,x,d,m,X0,X1,col60,-map_pow]
 change (Matrix.of fun j:Fin 4=>
   ![Rz (b:=b) (r j),l.X0 r j,l.X1 r j,l.col60 r (fun j=>C ((r j)^q)^4) j]).det=0 at a
 rw[←ma,←cramer_transpose_apply,cramer_eq_adjugate_mulVec] at a
 change c ⬝ᵥ y=0 at a
 have e:c 0=pivot x d:=pivot_eq x d m
 simp[dotProduct,Fin.sum_univ_four,y,e,-map_pow] at a
 rw[←sub_eq_zero,sub_eq_add_neg,CharTwo.neg_eq]
 linear_combination a
end
section
theorem vander60 (x:F) {n:ℤ} (z:Fin 6→K[X]) (dist:∀j k,j≠k→IsUnit (z j-z k))
 (c:Fin 6→K[X]) (h:∀j,At4 i x ((vandermonde z) j ⬝ᵥ c) n) (a:Fin 6):
 At4 i x (c a) n:=by
 let M:=vandermonde z
 have hu:IsUnit M.det:=Six47.unit_vander z dist
 have hn:=hu.ne_zero
 have hv:v4 i x M.det=0:=by
  have w:=vdvd i x (one_ne_zero: (1:K[X])≠0) (show M.det∣(1:K[X]) from hu.dvd)
  rw[vunit i x (by simp: ((1:K[X]).map i).eval x≠0)] at w
  exact le_antisymm w (vnn ..)
 have f:At4 i x ((M.adjugate *ᵥ (M *ᵥ c)) a) n:=by
  change At4 i x (∑j,M.adjugate a j*(M *ᵥ c) j) n
  exact Batch.sumA x _ _ _ (fun j _=>((a40 i x _).mul (h j)).weaken (by omega))
 rw[Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec] at f
 change At4 i x (M.det*c a) n at f
 intro ca
 have u:=f (mul_ne_zero hn ca)
 rwa [vmul i x hn ca,hv,zero_add] at u
def vcoeff60 (a b c d e r t:K[X]) (m:Fin 4→K[X]):Fin 6→K[X]:=
 ![a*r*m 0+c*m 2,a*t*m 0+c*m 3,a*r*m 1+b*r*m 0+d*m 2,a*t*m 1+b*t*m 0+d*m 3,
   b*r*m 1+e*m 2,b*t*m 1+e*m 3]
def G60 (c d e w:K[X]):=c+d*w^2+e*w^4
def probe60 (a b c d e r t:K[X]) (m:Fin 4→K[X]) (w:K[X]):=
 (a+b*w^2)*(r+w*t)*(m 0+w^2*m 1)+G60 c d e w*(m 2+w*m 3)
theorem extract60 (x:F) {n:ℤ} (z:Fin 6→K[X]) (dist:∀j k,j≠k→IsUnit (z j-z k))
 (a b c d e r t:K[X]) (m:Fin 4→K[X])
 (h:∀j,At4 i x (probe60 a b c d e r t m (z j)) n) (w:K[X]):
 At4 i x (G60 c d e w*(r*m 3+t*m 2)) n:=by
 let y:=vcoeff60 a b c d e r t m
 have g (j:Fin 6):At4 i x (y j) n:=by
  apply vander60 x z dist y _ j
  intro k
  convert h k using 1
  simp[vandermonde_apply,dotProduct,Fin.sum_univ_succ,y,vcoeff60,probe60,G60]
  ring
 have q (j k:Fin 6) (u:K[X]):At4 i x ((t*y j+r*y k)*u) n:=by
  have p (v:K[X]) (j:Fin 6):At4 i x (v*y j) n:=((a40 i x v).mul (g j)).weaken (by omega)
  exact (((p _ j).add (p _ k)).mul (a40 i x _)).weaken (by omega)
 convert ((q 0 1 1).add (q 2 3 (w^2))).add (q 4 5 (w^4)) using 1
 simp[y,vcoeff60,G60]
 linear_combination -(a+b*w^2)*(m 0+w^2*m 1)*r*t*CharTwo.two_eq_zero (R:=K[X])
end
section
def h₀60:=l.a0^4+Ndom*l.c0^4
def h₁60:=l.a1^4+Ndom*l.c1^4
theorem fee60 {z:K} (hz:z∈l.V):
 f.a z*b.m z^2=f.b z*l.L z^4*(l.h₀60+C (z^q)^4*l.h₁60)*r.l:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 have be:=(b.row _ (l.sub hz)).beq
 rw[←b.ae (l.sub hz),←b.βe (l.sub hz),l.ae z hz,l.ce z hz,mul_pow,mul_pow,
    show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char_pow _ _ 2 2] at ae
 rw[←b.me (l.sub hz)] at be
 simp only[mul_pow] at ae
 unfold h₀60 h₁60
 linear_combination f.b z*r.l*ae+f.a z*be
variable {U:Finset K}
theorem ratio60 (miss:b.Missed63) (hq:q=1∨q=2) (su:U⊆l.V) (sz:6≤U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree):
 ∃A B c d e:K[X],∀z∈U,G60 c d e (zc47 q z)≠0 ∧
  f.a z*G60 c d e (zc47 q z)=f.b z*((A+B*zc47 q z^2)*((p.B 0)^2+zc47 q z*(p.B 1)^2)):=by
 obtain ⟨R,u,v,k,rn,h⟩:=l.poly60 miss hq su sz same
 refine ⟨R^2*r.l*l.h₀60,R^2*r.l*l.h₁60,u^2,v^2,k^2,?_⟩
 intro z hz
 have e:=congrArg (fun a:K[X]=>a^2) (h z hz)
 change (R*(b.m z*p.BB z))^2=(l.L z^2*(u+v*C (z^q)^2+k*C (z^q)^4))^2 at e
 have d:(R*(b.m z*p.BB z))^2=l.L z^4*G60 (u^2) (v^2) (k^2) (zc47 q z):=by
  rw[e,mul_pow,add_pow_char _ _ 2,add_pow_char _ _ 2]
  unfold zc47 G60;ring
 constructor
 ·intro eq
  have n:=pow_ne_zero 2 (mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (su hz))) (b.row z (l.sub (su hz))).bb))
  apply n
  rw[d,eq,mul_zero]
 apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (su hz)))
 unfold Parts.BB part at d
 rw[mul_pow,mul_pow,add_pow_char _ _ 2] at d
 unfold zc47 at *
 linear_combination -f.a z*d+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*l.fee60 (su hz)
end
section
variable {U:Finset K}
section
def virtual60 (p:Parts (s:=s) r):Fin 4→K[X]:=![0,0,(p.B 1)^2,(p.B 0)^2]
theorem split60 (miss:b.Missed63) (hq:q=1∨q=2) (su:U⊆l.V) (sz:6≤U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (m:Fin 4→K[X]) (det:∀z∈U,g.t^2*b.B∣m ⬝ᵥ f.row z)
 {u:K} (hu:u∈l.V):
 g.t^2*l.triple60 hu^2∣m ⬝ᵥ virtual60 p:=by
 obtain ⟨A,B,c,d,e,eq⟩:=l.ratio60 miss hq su sz same
 obtain ⟨w,inj,hw⟩:=six_labels60 sz
 have dist:∀j k:Fin 6,j≠k→IsUnit (zc47 q (w j)-zc47 q (w k)):=fun _ _ ne=>zc47_unit hq (inj.ne ne)
 have yn:l.triple60 hu≠0:=loc_nonzero _
 apply at4_dvd47 i (mul_ne_zero (pow_ne_zero _ g.tn) (pow_ne_zero _ yn))
 intro x nz
 rw[vmul i x (pow_ne_zero _ g.tn) (pow_ne_zero _ yn),vpow i x g.tn,vpow i x yn]
 let τ:=v4 i x g.t
 let Yt:=v4 i x (l.triple60 hu)
 by_cases h:0<v4 i x b.T
 case neg=>
  have y:=b.triple_score50 (l.sub hu) x
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at h
  have:=vnn i x (p.FF b.y)
  have:=vnn i x g.t
  have:=vnn i x Ndom
  have:=vnn i x (m ⬝ᵥ virtual60 p)
  unfold triple60;dsimp at y
  omega
 let P (z:K):=G60 c d e (zc47 q z)
 obtain ⟨a,ha,lo⟩:=Finset.exists_min_image U (fun z=>v4 i x (P z)) (Finset.card_pos.mp (by omega))
 let n:=2*τ+2*Yt+v4 i x (P a)
 have cost (z:K) (hz:z∈U):At4 i x (probe60 A B c d e ((p.B 0)^2) ((p.B 1)^2) m (zc47 q z)) n:=by
  intro nn
  let M:=probe60 A B c d e ((p.B 0)^2) ((p.B 1)^2) m (zc47 q z)
  have id:f.b z*M=(m ⬝ᵥ f.row z)*P z:=by
   simp[M,probe60,dotProduct,Fin.sum_univ_four,Family47.row,P,-map_pow]
   unfold zc47
   have fz:=(eq z hz).2
   unfold zc47 at fz
   linear_combination -(m 0+C (z^q)^4*m 1)*fz
  have hs:=l.sub (su hz)
  have bn:=(b.row z hs).b_ne
  have mn:m ⬝ᵥ f.row z≠0:=by
   intro zn
   rw[zn,zero_mul] at id
   exact mul_ne_zero bn nn id
  have q0:=congrArg (v4 i x) id
  have bnz:M≠0:=nn
  rw[vmul i x bn bnz,vmul i x mn (eq z hz).1] at q0
  have hd:=vdvd i x mn (det z hz)
  rw[vmul i x (pow_ne_zero _ g.tn) b.bn,vpow i x g.tn] at hd
  have h0:=b.extra60 z hs x h
  change _+2*v4 i x (l.triple60 (su hz))≤_ at h0
  rw[l.trip60 (su hz) hu] at h0
  have lb:=lo _ hz
  change n≤v4 i x M
  unfold n τ Yt P at *;omega
 have e0:=extract60 x (fun j=>zc47 q (w j)) dist A B c d e ((p.B 0)^2) ((p.B 1)^2) m
  (fun j=>cost _ (hw j)) (zc47 q a)
 have fr:m ⬝ᵥ virtual60 p=(p.B 0)^2*m 3+(p.B 1)^2*m 2:=by
  simp[virtual60,dotProduct,Fin.sum_univ_four];ring
 rw[←fr] at e0
 have pay:=e0 (mul_ne_zero (eq a ha).1 nz)
 rw[vmul i x (eq a ha).1 nz] at pay
 change n≤v4 i x (P a)+_ at pay
 unfold n τ Yt at pay
 omega
end
section
theorem row_bound60 {z:K} (hz:z∈b.W) (j:Fin 4):(f.row z j).natDegree≤b.κ:=by
 let y:=b.row z hz
 have same:cost y.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have h:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn AbRow.low,locator_degree] at h
 have bg:=congrArg natDegree y.b
 rw[natDegree_mul f.hn y.b_ne] at bg
 obtain ⟨a,d,_⟩:=degABC y.D
 rw[←y.a] at a
 norm_num[wY,cost] at a d same
 have ta:(f.a z).natDegree≤b.κ:=by omega
 have tb:(f.b z).natDegree≤b.κ:=by omega
 have aux (n:ℕ) {u:K[X]} (k:u.natDegree≤b.κ):(C (z^q)^n*u).natDegree≤b.κ:=
  natDegree_mul_le.trans (by rw[←map_pow,natDegree_C,zero_add];exact k)
 fin_cases j
 ·exact ta
 ·exact aux _ ta
 ·exact tb
 ·exact aux _ tb
theorem virt_swap60 (A:Matrix (Fin 4) (Fin 4) K[X]) (an:A.det≠0) {z:K} (h:z∈b.W):
 ∃j:Fin 4,(A.updateRow j (virtual60 p)).det≠0:=by
 by_contra! eq
 have zero:A.transpose.adjugate *ᵥ (virtual60 p)=0:=by
  funext j
  have e:=eq j
  rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec] at e
  exact e
 have v:=congrArg (fun u=>A.transpose *ᵥ u) zero
 rw[Matrix.mulVec_mulVec,Matrix.mul_adjugate,Matrix.smul_mulVec,Matrix.one_mulVec,
   Matrix.mulVec_zero,Matrix.det_transpose] at v
 have n (j:Fin 4):virtual60 p j=0:=(mul_eq_zero.mp (congrFun v j)).resolve_left an
 have n0:p.B 0=0:=sq_eq_zero_iff.mp (n 3)
 have n1:p.B 1=0:=sq_eq_zero_iff.mp (n 2)
 exact (b.row z h).bb (by simp[Parts.BB,part,n0,n1])
theorem swap_limit60 (A:Matrix (Fin 4) (Fin 4) K[X]) (ha:∀j,∃z∈b.W,A j=f.row z)
 (j:Fin 4):
 let w:=max (p.B 0).natDegree (p.B 1).natDegree
 (A.updateRow j (virtual60 p)).det.natDegree≤3*b.κ+2*w:=by
 intro w
 rw[←Matrix.det_transpose]
 apply (det_degree _ (fun m=>if m=j then 2*w else b.κ) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro u m
 rw[Matrix.transpose_apply]
 by_cases h:m=j
 ·subst m
  rw[ite_eq_left rfl,Matrix.updateRow_self]
  fin_cases u<;>simp[virtual60,w,natDegree_pow]
 rw[ite_eq_right h,Matrix.updateRow_ne h]
 obtain ⟨z,hz,eq⟩:=ha m
 rw[eq]
 exact row_bound60 hz _
theorem update60 (A:Matrix (Fin 4) (Fin 4) K[X]) (j:Fin 4) (v:Fin 4→K[X]):
 (A.updateRow j v).det=A.transpose.adjugate j ⬝ᵥ v:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
end
section
theorem narrow60 (miss:b.Missed63) (hq:q=1∨q=2) (su:U⊆l.V) (sz:6≤U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (nf:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent)
 {z:K} (hz:z∈l.V):
 let y:=b.row z (l.sub hz)
 4*(y.D.n3:ℤ)+2*((g.t.natDegree:ℤ)+r.l.natDegree)+2097156+b.B.natDegree≤
 10*(b.κ:ℤ)+4*r.l.natDegree:=by
 intro y
 obtain ⟨A,an,rows⟩:=(f.restrict (su.trans (l.sub.trans b.sub))).select_rows nf
 have hr (j:Fin 4):∃z∈b.W,A j=f.row z:=by
  obtain ⟨w,hw,ew⟩:=rows j
  exact ⟨w,l.sub (su hw),ew⟩
 obtain ⟨j,mn⟩:=virt_swap60 A an (l.sub hz)
 have e (w:K) (hw:w∈U):g.t^2*b.B∣A.transpose.adjugate j ⬝ᵥ f.row w:=by
  rw[←update60]
  apply b.det60
  intro k
  by_cases h:k=j
  ·subst k;exact ⟨w,l.sub (su hw),Matrix.updateRow_self ..⟩
  obtain ⟨u,hu,eq⟩:=hr k
  exact ⟨u,hu,(Matrix.updateRow_ne h).trans eq⟩
 have dv:=l.split60 miss hq su sz same _ e hz
 rw[←update60] at dv
 have d:=natDegree_le_of_dvd dv mn
 rw[natDegree_mul (pow_ne_zero _ g.tn) (pow_ne_zero _ (show l.triple60 hz≠0 from loc_nonzero _)),
   natDegree_pow,natDegree_pow,triple60,Twin.triple_degree49] at d
 have cap:=swap_limit60 A hr j
 dsimp only at cap
 have all (j:Fin 2):4*(p.B j).natDegree+2097156+b.B.natDegree≤
  2*(g.t.natDegree+r.l.natDegree)+4*b.κ:=by
  by_cases zn:p.B j=0
  ·have:=p.bz48 g b.B b.κ b.bn b.vd y
   rw[zn,natDegree_zero];omega
  exact p.bdegree48 g b.B b.κ b.bn b.vd j zn
 have x:=all 0
 have x1:=all 1
 unfold y
 omega
theorem demand60 (miss:b.Missed63) (hq:q=1∨q=2) (su:U⊆l.V) (sz:6≤U.card)
 (same:∀z∈U,∀y∈U,(l.L z).natDegree=(l.L y).natDegree)
 (nf:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent)
 {z:K} (hz:z∈l.V):
 let y:=b.row z (l.sub hz)
 4*(105255+(b.β z).natDegree)+3*b.B.natDegree+5*r.l.natDegree+4*y.E.natDegree+
    4*(p.BB z).natDegree+3000<2*y.J.natDegree+2*y.Δ.natDegree+14*y.D.n3:=by
 intro y
 obtain ⟨h,u⟩:=b.cheap60 (l.sub hz)
 have bill:=(b.meas z (l.sub hz)).bill60 h (by positivity) u (l.narrow60 miss hq su sz same nf hz)
 unfold y;omega
end
end
section
def inE60 (x:F) (w:K):ℤ:=if 0<v4 i x b.T then v4 i x (l.e49 w) else 0
theorem light60 (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=2000) (sub:U⊆l.V.erase z)
 (x:F) (ht:0<v4 i x b.T) (small:v4 i x (b.row z (l.sub hz)).J≤1+v4 i x (b.row z (l.sub hz)).E):
 let a:=b.row z (l.sub hz)
 1995*(2*v4 i x a.J+2*v4 i x a.Δ+14*v4 i x (l.triple60 hz))≤
   1995*(3*v4 i x b.B+5*v4 i x r.l+2*v4 i x a.E)+∑w∈U,l.flux60 x z w:=by
 intro a
 let lhs:=2*v4 i x a.J+2*v4 i x a.Δ+14*v4 i x (l.triple60 hz)
 let rhs:=3*v4 i x b.B+5*v4 i x r.l+2*v4 i x a.E
 have h (w:K) (hw:w∈U):lhs≤rhs+l.flux60 x z w:=by
  obtain ⟨ne,hy⟩:=Finset.mem_erase.mp (sub hw)
  have bound:=b.cross_inside (l.sub hz) (l.sub hy) (l.cross_ne hq ok hz hy ne) x ht
  have v:=b.extra60 z (l.sub hz) x ht
  have ev:=a.vmb i x
  have je:=a.j_even i x
  have yt:=vnn i x (l.triple60 hz)
  have ll:=vnn i x r.l
  have nn:=vnn i x (f.b z)
  have ee:=vnn i x (l.e49 w)
  unfold lhs rhs a at *
  rw[flux60]
  by_cases h:0<v4 i x (l.triple60 hz)
  ·have e:=((b.triple_row53 (l.sub hz) (l.sub hy) x h).1)
   have bv:=(b.triple_b52 (l.sub hz) x ht h).1
   have tr:=(Twin.vtriple49 i x h).2
   rw[e49,dite_eq_left hy]
   unfold triple60 at *
   omega
  unfold triple60 at *
  omega
 have q0:(∑ _∈U,lhs)≤(∑ _∈U,rhs)+∑w∈U,l.flux60 x z w:=by
  rw[←Finset.sum_add_distrib];exact Finset.sum_le_sum h
 rw[Finset.sum_const,Finset.sum_const,card,nsmul_eq_mul,nsmul_eq_mul] at q0
 have nn:=Finset.sum_nonneg (s:=U) (fun w _=>l.flux_nn x z w)
 change 1995*lhs≤1995*rhs+_
 omega
theorem point49 (miss:b.Missed63) (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=2000) (sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree) (x:F):
 let a:=b.row z (l.sub hz)
 1995*(2*v4 i x a.J+2*v4 i x a.Δ+14*v4 i x (l.triple60 hz)+2*l.inE60 x z)≤
   1995*(3*v4 i x b.B+5*v4 i x r.l+4*v4 i x a.E+4*v4 i x (p.BB z))+
   ∑w∈U,(4*v4 i x (b.cross z w)+2*l.inE60 x w):=by
 intro a
 have vtr:=b.triple_score50 (l.sub hz) x
 dsimp only at vtr
 have e:=vnn i x a.E
 have d:=vnn i x a.Δ
 have w:=vnn i x (p.BB z)
 have t:=vnn i x b.T
 have ll:=vnn i x r.l
 have bb:=vnn i x b.B
 have n:=vnode i x
 have j:=a.j_even i x
 by_cases h:0< v4 i x b.T
 ·have eq:l.inE60 x z=v4 i x a.E:=by rw[inE60,ite_eq_left h,e49,dite_eq_left hz]
  rw[eq]
  simp only[inE60,ite_eq_left h]
  change _≤_+∑w∈U,l.flux60 x z w
  by_cases hi:1+v4 i x a.E<v4 i x a.J
  ·obtain ⟨A,an,fd,dd,dv,pay⟩:=l.cheap49 miss hq ok hz U card sub same x h
   obtain ⟨M,eM⟩:=dv
   have mn:M≠0:=right_ne_zero_of_mul (show l.triple60 hz^2*M≠0 by rw[←eM];exact an)
   have tn:l.triple60 hz≠0:=loc_nonzero _
   rw[eM,mul_assoc,mul_comm g.t] at fd dd
   rw[eM,vmul i x (pow_ne_zero _ tn) mn,vpow i x tn] at pay
   have fdm:g.t∣M*p.FF z:=(mul_dvd_mul_iff_left (pow_ne_zero _ tn)).mp fd
   have ddm:g.t∣M*p.dd g z:=(mul_dvd_mul_iff_left (pow_ne_zero _ tn)).mp dd
   have u:=a.high i x (by omega) mn fdm ddm
   have v:=b.extra60 z (l.sub hz) x h
   change _+2*v4 i x (l.triple60 hz)≤_ at v
   have n0:=vnn i x (l.triple60 hz)
   omega
  have p0:=l.light60 hq ok hz U card sub x h (le_of_not_gt hi)
  change 1995*(2*v4 i x a.J+2*v4 i x a.Δ+14*v4 i x (l.triple60 hz))≤
   1995*(3*v4 i x b.B+5*v4 i x r.l+2*v4 i x a.E)+_ at p0
  omega
 ·simp only[inE60,ite_eq_right h,mul_zero,add_zero]
  have sn:0≤∑w∈U,4*v4 i x (b.cross z w):=Finset.sum_nonneg (fun w _=>mul_nonneg (by decide) (vnn ..))
  have h0:v4 i x b.T=0:=by omega
  have u:=b.outside_flux (l.sub hz) x h0
  rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) (p.fn g _ b.hy),vmul i x ndomN g.tn] at h0
  have g0:=vnn i x (p.FF b.y)
  have g1:=vnn i x g.t
  have v:=a.vj i x
  unfold a triple60 at *
  omega
end
section
def scope60 (w:K):Finset F:=if h:w∈l.V then
 let a:=b.row w (l.sub h)
 ((a.J.map i).roots.toFinset ∪ (a.Δ.map i).roots.toFinset) ∪ ((l.triple60 h).map i).roots.toFinset
 else ∅
def mesh60:Finset F:=l.V.biUnion l.scope60
def price60 (z:K):ℤ:=∑x∈l.mesh60,l.inE60 x z
theorem sum60 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=2000) (sub:U⊆l.V.erase z)
 (le:∀w∈U,(b.β w).natDegree≤(b.β z).natDegree)
 (maxe:∀w∈U,l.price60 w≤l.price60 z):
 (∑x∈l.mesh60,∑w∈U,(4*v4 i x (b.cross z w)+2*l.inE60 x w))≤
 1995*(4*(105255+((b.β z).natDegree:ℤ))+2*l.price60 z+3000):=by
 rw[Finset.sum_comm]
 let d:ℤ:=105255+((b.β z).natDegree:ℤ)
 have bound (w:K) (hw:w∈U):
   (∑x∈l.mesh60,(4*v4 i x (b.cross z w)+2*l.inE60 x w))≤4*d+2*l.price60 z:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have h:=b.cross_degree (l.sub hz) (l.sub (Finset.mem_of_mem_erase (sub hw))) (le w hw)
  have:=vSum i (b.cross z w) l.mesh60
  have hi:=maxe w hw
  unfold d price60 at *
  omega
 have q:=Finset.sum_le_sum bound
 rw[Finset.sum_const,card,nsmul_eq_mul] at q
 have cb:=b.βdg (l.sub hz)
 let a:=b.row z (l.sub hz)
 have ec:a.E.natDegree≤79684:=a.acaps.2.2.1
 have wc:l.price60 z≤79684:=by
  have cut (x:F) (_:x∈l.mesh60):l.inE60 x z≤v4 i x a.E:=by
   rw[inE60,e49,dite_eq_left hz]
   split
   ·exact le_rfl
   exact vnn ..
  have:=vSum i a.E l.mesh60
  have low:=Finset.sum_le_sum cut
  unfold price60
  omega
 unfold d at *
 omega
theorem totals60 (miss:b.Missed63) (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 {z:K} (hz:z∈l.V) (U:Finset K) (card:U.card=2000) (sub:U⊆l.V.erase z)
 (same:∀j∈U,∀k∈U,(l.L j).natDegree=(l.L k).natDegree)
 (le:∀w∈U,(b.β w).natDegree≤(b.β z).natDegree)
 (maxe:∀w∈U,l.price60 w≤l.price60 z):
 let y:=b.row z (l.sub hz)
 2*y.J.natDegree+2*y.Δ.natDegree+14*y.D.n3≤
  4*(105255+(b.β z).natDegree)+3*b.B.natDegree+5*r.l.natDegree+4*y.E.natDegree+
    4*(p.BB z).natDegree+3000:=by
 intro y
 have ss:((y.J.map i).roots.toFinset ∪ (y.Δ.map i).roots.toFinset) ∪
   ((l.triple60 hz).map i).roots.toFinset ⊆l.mesh60:=by
  have e:l.scope60 z⊆l.mesh60:=Finset.subset_biUnion_of_mem l.scope60 hz
  rw[scope60,dite_eq_left hz] at e;exact e
 have jj:=vFull i y.J l.mesh60 (Finset.subset_union_left.trans (Finset.subset_union_left.trans ss))
 have dd:=vFull i y.Δ l.mesh60 (Finset.subset_union_right.trans (Finset.subset_union_left.trans ss))
 have tv:=vFull i (l.triple60 hz) l.mesh60 (Finset.subset_union_right.trans ss)
 have ty:(l.triple60 hz).natDegree=y.D.n3:=Twin.triple_degree49
 rw[ty] at tv
 have h:=Finset.sum_le_sum (s:=l.mesh60) fun x _=> l.point49 miss hq ok hz U card sub same x
 have q:=l.sum60 hz U card sub le maxe
 simp only[Finset.sum_add_distrib,←Finset.mul_sum] at h q
 have:=vSum i b.B l.mesh60
 have:=vSum i r.l l.mesh60
 have:=vSum i y.E l.mesh60
 have:=vSum i (p.BB z) l.mesh60
 unfold y at *
 unfold price60 at q
 omega
end
end Pen
end Batch
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
namespace Family47
open Span47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
theorem extend_eq47 {u v:K→ K[X]} {i j:ℕ} (hu:Param47 S i u) (hv:Param47 S j v)
  {U:Finset K} (sub:U⊆S) (su:i< U.card) (sv:j< U.card)
  (e:∀z∈U,u z=v z): ∀z∈S,u z=v z:=by
 intro z hz
 rw[hu.interpolate sub su z hz,hv.interpolate sub sv z hz]
 exact Finset.sum_congr rfl fun y hy=>by rw[e _ hy]
theorem extendDependent47 (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z))
  (hq:q=1∨q=2) {U:Finset K} (sub:U⊆S) (hs:100≤ U.card)
  (dep:(f.restrict sub).Dependent):f.Dependent:=by
 obtain ⟨A,B,C0,D0,n,e⟩:=dep
 have x:=Param47.scalar (S:=S) q
 have u:=(Param47.const (S:=S) f.H).mul (pa.mul ((Param47.const A).add
   ((x.pow 4).mul (Param47.const B))))
 have v:=pb.mul ((Param47.const C0).add ((x.pow 2).mul (Param47.const D0)))
 refine ⟨A,B,C0,D0,n,?_⟩
 have r:=extend_eq47 u v sub (by omega) (by omega)
 intro z hz
 apply mul_left_cancel₀ f.hn
 rw[←mul_assoc f.H (f.b z)]
 apply r _ z hz
 intro y hy
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
theorem extendLinear47 (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z))
  (hq:q=1∨q=2) {U:Finset K} (sub:U⊆S) (hs:100≤ U.card)
  (lin:(f.restrict sub).Linear):f.Linear:=by
 obtain ⟨A,B,C0,n,e⟩:=lin
 have x:=Param47.scalar (S:=S) q
 have u:=(Param47.const (S:=S) f.H).mul (pa.mul ((Param47.const A).add
   ((x.pow 2).mul (Param47.const B))))
 have v:=pb.mul (Param47.const C0)
 refine ⟨A,B,C0,n,?_⟩
 have r:=extend_eq47 u v sub (by omega) (by omega)
 intro z hz
 apply mul_left_cancel₀ f.hn
 rw[←mul_assoc f.H (f.b z)]
 apply r _ z hz
 intro y hy
 rw[mul_assoc f.H (f.b y)]
 exact congrArg (fun x:K[X]=>f.H*x) (e y hy)
end Family47
section
attribute [local irreducible] Ndom
set_option maxHeartbeats 1300000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} {f:Family47 S q}
noncomputable section
namespace Span47
variable {s:f.Span47}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open B6407NativeLabelAssembly
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
namespace Pen
variable {b:Batch g p i} (l:Pen b)
section
theorem nonconstant (miss:b.Missed63) (hq:q=1∨q=2) (ok:l.a0*l.c1+l.a1*l.c0≠0)
 (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z)):f.Dependent:=by
 obtain ⟨U,su,sz,same⟩:=l.subset60
 by_contra nf
 have n:¬(f.restrict (su.trans (l.sub.trans b.sub))).Dependent:=
  fun h=>nf (f.extendDependent47 pa pb hq _ (by omega) h)
 have pc:Param47 l.V (max 0 (q+0)) (fun z=>l.c0+C (z^q)*l.c1):=
  (Param47.const _).add ((Param47.scalar q).mul (Param47.const _))
 obtain ⟨V,sv,big,sc⟩:=pc.select_degree su (Finset.card_pos.mp (by omega))
 obtain ⟨z,hz,hi⟩:=Finset.exists_max_image V l.price60 (Finset.card_pos.mp (by omega))
 have hv:=sv.trans su
 have hc:=Finset.card_erase_of_mem hz
 obtain ⟨A,sa,card⟩:=Finset.exists_subset_card_eq (show 2000≤(V.erase z).card by omega)
 have av:A⊆V:=sa.trans (Finset.erase_subset _ _)
 have sub:A⊆l.V.erase z:=by
  intro w hw
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (sa hw)).1,hv (av hw)⟩
 have low (w:K) (hw:w∈A):(b.β w).natDegree≤(b.β z).natDegree:=by
  have ce (a:K) (ha:a∈V):(b.β a).natDegree=(l.L a).natDegree+(l.c0+C (a^q)*l.c1).natDegree:=by
   have nn:=b.βn (l.sub (hv ha))
   rw[l.ce a (hv ha)] at nn ⊢
   exact natDegree_mul (l.ln (hv ha)) (right_ne_zero_of_mul nn)
  rw[ce _ (av hw),ce _ hz,same _ (sv (av hw)) _ (sv hz),sc _ (av hw) _ hz]
 have pay:=l.totals60 miss hq ok (hv hz) A card sub
  (fun _ ha _ hb=>same _ (sv (av ha)) _ (sv (av hb))) low (fun _ ha=>hi _ (av ha))
 exact (not_lt_of_ge pay) (l.demand60 miss hq su (by omega) same n (hv hz))
end
section
def cost:=(l.a0^4+Ndom*l.c0^4)*r.l
theorem fee (k:l.a1=0∧l.c1=0) {z:K} (hz:z∈l.V):
  f.a z*b.m z^2=f.b z*l.L z^4*l.cost:=by
 have ae:=(b.row _ (l.sub hz)).aeq
 have be:=(b.row _ (l.sub hz)).beq
 rw[←b.ae (l.sub hz),←b.βe (l.sub hz),l.ae z hz,l.ce z hz,k.1,k.2,mul_zero,
  add_zero,add_zero] at ae
 rw[←b.me (l.sub hz)] at be
 unfold cost
 linear_combination f.b z*r.l*ae+f.a z*be
include l in
theorem dependent (miss:b.Missed63) (hq:q=1∨q=2) (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z)):
 f.Dependent:=by
 rcases l.kind with k|non
 case inr=>exact l.nonconstant miss hq non pa pb
 obtain ⟨W,sub,sz,R,U,V,rn,eq⟩:=l.interpolation miss hq k
 apply f.extendDependent47 pa pb hq (sub.trans (l.sub.trans b.sub)) sz
 refine ⟨U^2,V^2,R^2*l.cost*(p.B 0)^2,R^2*l.cost*(p.B 1)^2,?_,?_⟩
 ·obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< W.card)
  have nz:=mul_ne_zero rn (mul_ne_zero (b.mn (l.sub (sub hz))) (b.row z (l.sub (sub hz))).bb)
  by_cases u:U=0
  ·have v:V≠0:=by
    intro e
    apply nz
    rw[eq z hz,e,u,mul_zero,add_zero,mul_zero]
   exact Or.inr (Or.inl (pow_ne_zero _ v))
  ·exact Or.inl (pow_ne_zero _ u)
 ·intro z hz
  change f.a z*(U^2+C (z^q)^4*V^2)=f.b z*_
  have e:=congrArg (fun x:K[X]=>x^2) (eq z hz)
  change (R*(b.m z*p.BB z))^2=(l.L z^2*(U+C (z^q)^2*V))^2 at e
  rw[mul_pow (l.L z^2),add_pow_char _ _ 2] at e
  have dd:=l.fee k (sub hz)
  apply mul_left_cancel₀ (pow_ne_zero 4 (l.ln (sub hz)))
  unfold Parts.BB part at e
  rw[mul_pow,mul_pow,add_pow_char _ _ 2] at e
  linear_combination -f.a z*e+R^2*((p.B 0)^2+C (z^q)^2*(p.B 1)^2)*dd
end
end Pen
end Batch
end Square
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open B6407NativeLabelAssembly
theorem abRows63 (wide:f.Wide) (h:f.AbHard47):
  ∃ r:f.Rich,∃ wt:ℕ,∃ orders:I→ℕ,∀ t:Parts (s:=s) r,∀z∈S,∃ y:AbRow g t z,cost y.D+r.l.natDegree=wt∧y.D.k=orders∧¬CrossObjective6430 y.D:=by
 obtain ⟨_,_,u,wt,orders,h⟩:=h
 refine ⟨u,wt+1-5242875+u.l.natDegree,orders,?_⟩
 intro t z hz
 obtain ⟨D,σ,⟨w,flat,nop,_,_,_⟩,eqwt,ok,a,b,c,h1,_,_,_,_,hh⟩:=h z hz
 obtain ⟨e⟩:=w.cool flat
 have hq: ¬FourthRow47 D:=by
  intro o;apply nop;unfold CrossObjective6430
  iterate 10 right
  right
  unfold FourthRow47 at o;omega
 have ho:=hh.trans (split_native47 σ)
 have lh:u.l=loc (low D):=by
  apply mul_left_cancel₀ f.hn
  rw[u.hl,loc_split σ,ho]
  ring
 refine ⟨⟨hz,wide,D,σ,w,e,hq,a,b,c,lh,ho,h1⟩,?_,ok,nop⟩
 change D.W_F+1-5242875+u.l.natDegree=_
 rw[eqwt]
section
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i:K →+* F)
include g p in
theorem batch63 (U:Finset K) (sub:U⊆S) (hs:9000000000≤ U.card)
  (det:g.DetCovered U) (nf:¬(f.restrict sub).Dependent)
  (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z))
  (data:∀z∈S,AbRow g p z) (κ:ℕ)
  (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ)
  (ord:∀z,∀h:z∈S,∀w,∀hw:w∈S,(data z h).D.k=(data w hw).D.k)
  (miss:∀z,∀hz:z∈S,¬CrossObjective6430 (data z hz).D):∃b:Batch g p i,b.Missed63:=by
 obtain ⟨y,sy⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have hy:=sub sy
 let T:=Ndom*g.t*p.FF y
 have tn:T≠0:=mul_ne_zero (mul_ne_zero ndomN g.tn) (p.fn g _ hy)
 have td:T.natDegree≤5000000:=by
  have d:=natDegree_mul_le (p:=Ndom) (q:=g.t)
  rw[locator_degree] at d
  have q:=p.fdz g (data y hy)
  have t:=g.td
  exact natDegree_mul_le.trans (by omega)
 have bn (z:K) (h:z∈S):=(data z h).b_ne
 have qn (z:K) (h:z∈S):(f.a z*(f.H*f.b z)).derivative≠0:=by
  rw[←(data z h).qeq];exact pow_ne_zero _ (data z h).qn
 obtain ⟨W,sw,c,e⟩:=selectOrders47 pa pb bn qn sub hs i T td
 have ws:=sw.trans sub
 obtain ⟨B,n,d,v⟩:=finite_common47 i W ws (by omega) pb bn T tn
  (fun z hz w hw x xx => (e z hz w hw x xx).2.1)
 let P:=loc (Twin.triple49 (data y hy).D)
 have sameP (z:K) (hz:z∈S):loc (Twin.triple49 (data z hz).D)=P:=by
  unfold P Twin.triple49
  rw[ord z hz y hy]
 have dd (M:Matrix (Fin 4) (Fin 4) K[X]) (h:∀i,∃z∈U,M i=f.row z):g.t^2*(B*P^2)∣M.det:=by
  refine det M h B P (fun z hz=>d z (sub hz)) ?_
  intro z hz
  rw[←sameP z (sub hz)]
  exact (data z (sub hz)).triple_dvd60
 have pn:P≠0:=loc_nonzero _
 have bp:=mul_ne_zero n (pow_ne_zero 2 pn)
 obtain ⟨cap,bc,vd,ud⟩:=g.trimCaps47 p data κ st U sub hs det nf _ bp dd
 obtain ⟨k⟩:=root4
 refine ⟨⟨W,by omega,fun z hz=>data z (ws hz),k,y,hy,T,rfl,?_,?_,B*P^2,bp,?_,κ,fun z hz w hw=>ord z (ws hz) w (ws hw),fun z hz=>st z (ws hz),cap,bc,vd,ud,?_,?_⟩,?_⟩
 ·exact fun z hz w hw x xx => (e z hz w hw x xx).1
 ·exact fun z hz w hw x xx => (e z hz w hw x xx).2
 ·intro z hz x ht
  rw[vmul i x n (pow_ne_zero _ pn)]
  exact (v z hz x ht).trans (le_add_of_nonneg_right (vnn ..))
 ·intro z hz x ht
  rw[sameP,vmul i x n (pow_ne_zero _ pn),vpow i x pn]
  have:=v z hz x ht;omega
 ·intro M h
  apply dd
  intro j
  obtain ⟨z,hz,m⟩:=h j
  exact ⟨z,sw hz,m⟩
 ·intro z hz
  exact miss z (ws hz)
end
end Square
theorem abBothFlat (s:f.Span47) (hard:f.Hard) (ab:f.AbHard47)
  (hq:q=1∨q=2) (hs:10000000000≤ S.card) (flat:∀j,s.T j=0):
  ∃U:Finset K,∃sub:U⊆S,500000000≤ U.card∧(f.restrict sub).Dependent:=by
 rcases s.primitiveSquare hard ab hq hs flat with dep|⟨t,g,U,sub,sz,det⟩
 ·exact dep
 by_cases e:(f.restrict sub).Dependent
 ·exact ⟨U,sub,by omega,e⟩
 obtain ⟨r,wt,orders,h⟩:=g.abRows63 hard.1 ab
 obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1< S.card by omega)
 obtain ⟨wide,_,_,rows⟩:=hard
 have bn (z:K) (hz:z∈S):=(rows z hz).1
 obtain ⟨p⟩:=g.parts r (g.zero_both r wide hq hx hy (bn x hx) (bn y hy) ne)
 let data (z:K) (hz:z∈S):=Classical.choose (h p z hz)
 have spec (z:K) (hz:z∈S) :
   cost (data z hz).D+r.l.natDegree=wt∧(data z hz).D.k=orders∧¬CrossObjective6430 (data z hz).D:=
  Classical.choose_spec (h p z hz)
 obtain ⟨b,miss⟩:=g.batch63 p (algebraMap K (AlgebraicClosure K)) U sub sz det e ab.1 ab.2.1 data wt
  (fun z hz=>(spec z hz).1)
  (fun z hz w hw=>(spec z hz).2.1.trans (spec w hw).2.1.symm)
  (fun z hz=>(spec z hz).2.2)
 obtain ⟨l⟩:=b.pencil hq
 exact ⟨S,Finset.Subset.refl _,by omega,l.dependent miss hq ab.1 ab.2.1⟩
end Span47
end
end Family47
end
section
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Family47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
theorem abReduction47 (hard:f.Hard) (_wider:f.Wider) (ab:f.AbHard47)
  (hq:q=1∨q=2) (hs:10000000000≤ S.card):
  ∃U:Finset K,∃sub:U⊆S,100000000≤ U.card∧(f.restrict sub).Dependent:=by
 apply f.spanReduce47 hard hq hs
 intro s flat
 obtain ⟨U,sub,sz,dep⟩:=s.abBothFlat hard ab hq hs flat
 exact ⟨U,sub,by omega,dep⟩
end Family47
end
section
set_option maxHeartbeats 960000
namespace Family47
open V47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
theorem fullLinear47 (hard:f.Hard) (wide:f.Wider) (ready:f.GHard47∨f.AbHard47)
  (hq:q=1∨q=2) (hs:10000000000≤ S.card)
  (stable49: ∃den:ℕ,∀z∈S,(B6407ScaledShearPullback.denominator (f.a z)).natDegree=den):f.Linear:=by
 have data:Span47.Param47 S 84 f.a∧Span47.Param47 S 84 (fun z=>f.H*f.b z):=
  ready.elim (fun h=> ⟨h.1,h.2.1⟩) (fun h=> ⟨h.1,h.2.1⟩)
 have part:=ready.elim (fun g=> f.gReduction47 hard wide g hq hs)
  (fun ab=> f.abReduction47 hard wide ab hq hs)
 obtain ⟨U,sub,sz,dep⟩:=part
 have d:=f.extendDependent47 data.1 data.2 hq sub (by omega) dep
 obtain ⟨J,k,s,_,_,_,lin⟩:=f.lower47 hq (by omega) d hard wide ready stable49
 exact f.extendLinear47 data.1 data.2 hq k (by omega) lin
