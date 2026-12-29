import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionNormalized6432
import ProximityPrize.SubmissionBinaryLower.PackOfH16TotalMomentReceipts6407
import ProximityPrize.SubmissionBinaryLower.GroupOfFourthTwinEndLoc47
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.u9S
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private theorem nz (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
inductive Case where
 | product
 | flat
 | logarithm
noncomputable def Case.cap (route:Case) (n:ℤ):ℤ:=
 match route with
 | .product=> n/2
 | _=> 0
def Case.point (route:Case) (k θ a g R T V:ℤ):Prop:=
 match route with
 | .product=> R+T-(R+T)%2<=V
 | .flat=> (R+T)%2=0/\(θ+T-a)%2=0
 | .logarithm=> (R+T)%2=0/\-((θ+T-a)%2)<=V/\
  min (k/2-a-(k/2-a)%2) (θ+R-a-g-(θ+R-a-g)%2)-(θ+T-a)<=V
private def evenPart (x:ℤ):=x-x%2
private theorem bound (x:L) (v:G) (vn:v≠0):
 ∂ v=0\/evenPart (ord x v)<=ord x (∂ v):=by
 by_cases flat: ∂ v=0
 ·exact Or.inl flat
 exact Or.inr (ugV x vn flat)
theorem log_bound (w c u v:G) (wn:w≠0) (un:u≠0) (vn:v≠0)
 (du: ∂ u≠0) (eq:w=c^2+(u+v)) (x:L):
 -(ord x u%2)<=ord x (∂ u/u)/\
 min (evenPart (ord x w)) (evenPart (ord x v))-ord x u<=ord x (∂ u/u):=by
 have h: ∂ w+∂ v=∂ u:=by
  rw[eq,ufR,uhJ,zero_add,ufR,
   add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have low:=uhn x (show ∂ w+∂ v≠0 by rwa [h]) (bound x w wn) (bound x v vn)
 rw[h] at low
 have self:=ugV x un du
 rw[ord_div x du un]
 exact ⟨by omega,by omega⟩
theorem uCbv
 {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (p0:s.P0≠0) (qn:q≠0) (r:K[X])
 (p2:p^2=(D.gj 2*D.gj 0).derivative)
 (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
 (Rn:R≠0) (Tn:T≠0)
 (norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
  (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)
 : ∃ (t:Case) (v:G),v≠0/\(t=.logarithm->∂ (ext R*ext T)=0)/\
  deg v<=t.cap (NativeAlphaData.bound4 D s-2097152)/\
  ∀ x:L,
   let k:=ord x (ext (udG p q r))-4*udQ D x
   let θ:=ord x (ext (planeMap q))
   let a:=ord x (ext (planeMap (D.gj 2)))
   let g:=ord x (ext (planeMap A.G))
   k%2=0/\t.point k θ a g (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 let a:=planeMap (D.gj 2)
 let f:=A.layer.next
 let d:=planeMap A.layer.den
 let e:=planeMap A.G
 let c:=planeMap (C A.gamma)
 let g:=e/d
 let J:=f*A.phi*d/a
 let w:=(c*R)^2+g*J
 have an:a≠0:=nz _ D.ucc
 have fn:f≠0:=A.layer.next_ne
 have dn:d≠0:=nz _ A.layer.den_ne
 have qe:planeMap q=f*e^2:=A.layer.wronskian
 have en:e≠0:=fun z=> nz _ qn (by rw[qe,z,zero_pow (by decide),mul_zero])
 have pn:=A.phi_ne r p0 p2 q2 r2 norm
 have rel:=utn s p q r p2 q2 r2 R T norm
 have he:planeMap (C (Ndom.coeff 1))=c^4:=by
  unfold c
  rw[<-A.gamma_eq,map_pow,map_pow]
 have ue:ud5 s q r=f*A.phi^2:=A.shifted_eq r p2 q2 r2 norm
 rw[qe,ue,he] at rel
 have we:udG p q r=w^2*a^2:=by
  have term:g*J=f*A.phi*e/a:=by unfold g J;field_simp
  unfold w
  rw[term,add_pow_char _ _ 2,div_pow]
  field_simp
  linear_combination -rel-c^4*R^4*a^2*CharTwo.two_eq_zero (R:=E)
 have wn:w≠0:=fun z=> ukF s p q r p2 q2 r2
  (by rw[we,z,zero_pow (by decide),zero_mul])
 have ne (v:E) (n:v≠0):ext v≠0:=(_root_.map_ne_zero ext).mpr n
 obtain ⟨td,rd⟩:=A.u2l Tn norm
 have tl:4*deg (ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rwa [uec jK _ Tn]
 have rl:ext R+ext (planeMap A.nu)*ext T=0\/
  4*deg (ext R+ext (planeMap A.nu)*ext T)<=NativeAlphaData.bound4 D s-2097152:=by
  rw[<-map_mul,<-map_add]
  by_cases zero:R+planeMap A.nu*T=0
  ·left;rw[zero,map_zero]
  right
  rw[uec jK _ zero]
  exact rd.resolve_left zero
 let u:=planeMap q*T/a
 let y:=f*e*d*R/a
 have uu:u≠0:=div_ne_zero (mul_ne_zero (nz _ qn) Tn) an
 have yy:y≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero fn en) dn) Rn) an
 have split:w=(c*R)^2+(u+y):=by
  have ph:A.phi=d*R+e*T:=rfl
  unfold w g J u y
  rw[qe,ph]
  field_simp
  ring
 have wo (x:L):ord x (ext (udG p q r))=
  2*ord x (ext w)+2*ord x (ext a):=by
  rw[we,map_mul,map_pow,map_pow,ord_mul x (pow_ne_zero _ (ne _ wn)) (pow_ne_zero _ (ne _ an)),
   ord_pow x (ne _ wn),ord_pow x (ne _ an)]
  rfl
 have ke (x:L):(ord x (ext (udG p q r))-4*udQ D x)%2=0:=by
  have k:=wo x
  clear * - k
  omega
 by_cases prod: ∂ (ext R*ext T)=0
 ·have rt (x:L):(ord x (ext R)+ord x (ext T))%2=0:=by
   rw[<-ord_mul x (ne _ Rn) (ne _ Tn)]
   exact ucs.flat_order (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod x
  have uo (x:L):ord x (ext u)=ord x (ext (planeMap q))+ord x (ext T)-ord x (ext a):=by
   unfold u
   rw[map_div₀,map_mul,ord_div x (mul_ne_zero (ne _ (nz _ qn)) (ne _ Tn)) (ne _ an),
    ord_mul x (ne _ (nz _ qn)) (ne _ Tn)]
  by_cases flat: ∂ (ext u)=0
  ·refine ⟨.flat,1,one_ne_zero,(by intro hx;cases hx),by simp[Case.cap,spatialDegree],fun x=> ⟨ke x,rt x,?_⟩⟩
   rw[<-uo x]
   exact ucs.flat_order (ne _ uu) flat x
  refine ⟨.logarithm,∂ (ext u)/ext u,div_ne_zero flat (ne _ uu),fun _=> prod,?_,?_⟩
  ·rw[ufz flat (ne _ uu)]
   change _<=(0:ℤ)
   have c:=ujh _ flat
   clear * - c
   omega
  intro x
  have sx:ext w=(ext (c*R))^2+(ext u+ext y):=by rw[split,map_add,map_pow,map_add]
  have log:=log_bound _ _ _ _ (ne _ wn) (ne _ uu) (ne _ yy) flat sx x
  rw[uo] at log
  refine ⟨ke x,rt x,log.1,?_⟩
  have kd:=wo x
  have ht:0<=udQ D x:=by unfold udQ;split<;>decide
  have yt:ord x (ext (planeMap q))+ord x (ext R)-ord x (ext a)-ord x (ext e)<=
   ord x (ext y):=by
   have dn0:0<=ord x (ext d):=by unfold d;rw[ucj];positivity
   unfold y
   rw[qe,map_div₀,map_mul,map_pow,map_mul,map_mul,map_mul,
    ord_mul x (ne _ fn) (pow_ne_zero _ (ne _ en)),ord_pow x (ne _ en),
    ord_div x (mul_ne_zero (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn)) (ne _ an),
    ord_mul x (mul_ne_zero (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn)) (ne _ Rn),
    ord_mul x (mul_ne_zero (ne _ fn) (ne _ en)) (ne _ dn),ord_mul x (ne _ fn) (ne _ en)]
   clear * - dn0
   omega
  refine le_trans (sub_le_sub (min_le_min ?_ ?_) (le_refl _)) log.2
  ·unfold evenPart
   unfold a at kd
   clear * - kd ht
   omega
  ·unfold evenPart
   unfold a e at yt
   clear * - yt
   omega
 ·have cap:=ucs.uDAI (ext R) (ext T) (ext (planeMap A.nu))
   _ (ne _ Tn) (ucs.ext_deriv (ucs.nu_low A)) tl rl prod
  refine ⟨.product,∂ (ext R*ext T),prod,(by intro hx;cases hx),by change _<=(NativeAlphaData.bound4 D s-2097152)/2;omega,?_⟩
  intro x
  have h:=ugV x (mul_ne_zero (ne _ Rn) (ne _ Tn)) prod
  rw[ord_mul x (ne _ Rn) (ne _ Tn)] at h
  exact ⟨ke x,h⟩
end ProximityPrize.SubmissionBinaryLower.ubQ.u9S
end
section
section UnitGroupOfCrossCompanionPayer6432
section
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ubw uck
open ucF hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ubw uck
open ucF hiding grade
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
def seedWidth (q T J h d:ℕ):ℕ:=T+1-q*d-h*cut J d
private theorem width_tax (q T J h d v:ℕ) (grade:v=d-cut J d)
 (room:cut J d*(q+h)<=T):
 T-cut J d*(q+h)+1-q*v=seedWidth q T J h d:=by
 have eq:cut J d*(q+h)+q*v=q*d+h*cut J d:=by
  have e:cut J d+v=d:=by unfold cut at *;omega
  calc
   _=q*(cut J d+v)+h*cut J d:=by ring
   _=_:=by rw[e]
 unfold seedWidth
 omega
noncomputable def uCMq (w W s q T J t h:ℕ):
 GradedSlots w W s q T J t h ≃
  (e:ShearSlots w W s J t) × Fin (seedWidth q T J h e.1.val) where
 toFun:=by
  rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩
  change uck.grade e.val=d.val.val-cut J d.val.val at ge
  let z:ShearSlots w W s J t:=⟨d.val,⟨e,⟨by
   unfold uck.grade ucF.grade at *
   omega,
   d.property.1,d.property.2.1⟩⟩⟩
  refine ⟨z,⟨k.val,?_⟩⟩
  have hk:=k.isLt
  change k.val< T-cut J d.val.val*(q+h)+1-q*uck.grade e.val at hk
  rwa [width_tax q T J h _ _ ge d.property.2.2] at hk
 invFun:=by
  rintro ⟨⟨d,⟨e,he⟩⟩,k⟩
  obtain ⟨ge,ws,sl⟩:=he
  have ek:uck.grade e.val=d.val-cut J d.val:=by
   unfold uck.grade ucF.grade at *
   omega
  have time:cut J d.val*(q+h)<=T:=by
   have eq:cut J d.val*(q+h)+q*uck.grade e.val=q*d.val+h*cut J d.val:=by
    have de:cut J d.val+uck.grade e.val=d.val:=by
     unfold cut at *
     omega
    calc
     _=q*(cut J d.val+uck.grade e.val)+h*cut J d.val:=by ring
     _=_:=by rw[de]
   have hk:=k.isLt
   change k.val< seedWidth q T J h d.val at hk
   unfold seedWidth at hk
   omega
  let dd:Grades w W s q T J t h:=⟨d,ws,sl,time⟩
  refine ⟨dd,⟨⟨e,⟨k.val,?_⟩⟩,ek⟩⟩
  change k.val< T-cut J d.val*(q+h)+1-q*uck.grade e.val
  rw[width_tax q T J h _ _ ek time]
  exact k.isLt
 left_inv:=by rintro ⟨d,⟨⟨e,k⟩,ge⟩⟩;rfl
 right_inv:=by rintro ⟨⟨d,⟨e,he⟩⟩,k⟩;rfl
theorem uCMp (w W s q T J t h:ℕ):
 Fintype.card (GradedSlots w W s q T J t h)=
  ∑ e:ShearSlots w W s J t,seedWidth q T J h e.1.val:=by
 rw[Fintype.card_congr (uCMq w W s q T J t h),Fintype.card_sigma]
 simp only[Fintype.card_fin]
def gradedCount (w W s q T J t h:ℕ):ℕ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
  flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))
theorem uf2 (w W s q T J t h:ℕ) (hw:1< w):
 Fintype.card (GradedSlots w W s q T J t h)=gradedCount w W s q T J t h:=by
 rw[uCMp]
 let E:=(uCD5 w W s J t hw).trans (uCD6 w W s J t hw)
 have e (u:NestedSlots w W s J t):
  ((E.symm u:ShearSlots w W s J t).1.val)=u.1.val+(2*u.2.2.1.val+u.2.1.val):=by
  obtain ⟨⟨k,hk⟩,⟨r,hr⟩,⟨b,hb⟩,⟨x,hx⟩⟩:=u
  rfl
 have eq:=Fintype.sum_equiv E.symm
  (fun u:NestedSlots w W s J t=> seedWidth q T J h (u.1.val+(2*u.2.2.1.val+u.2.1.val)))
  (fun z:ShearSlots w W s J t=> seedWidth q T J h z.1.val) (fun u=> by rw[e])
 rw[<-eq]
 simp only[NestedSlots,Fintype.sum_sigma,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
  nsmul_eq_mul,Nat.cast_id]
 unfold gradedCount
 have inner (k r:ℕ):
  (∑ b:Fin (J/2+1),flatWidth w W s J t k r b.val*seedWidth q T J h (k+(2*b.val+r)))=
  ∑ b∈Finset.range (J/2+1),flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun b:ℕ=> flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 have middle (k:ℕ):
  (∑ r:Fin 2,∑ b∈Finset.range (J/2+1),
   flatWidth w W s J t k r.val b*seedWidth q T J h (k+(2*b+r.val)))=
  ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
   flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r)):=
  Fin.sum_univ_eq_sum_range
   (fun r:ℕ=> ∑ b∈Finset.range (J/2+1),
    flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) _
 simp_rw[inner,middle]
 exact Fin.sum_univ_eq_sum_range
  (fun k:ℕ=> ∑ r∈Finset.range 2,∑ b∈Finset.range (J/2+1),
   flatWidth w W s J t k r b*seedWidth q T J h (k+(2*b+r))) (s+1)
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped Classical BigOperators
set_option maxHeartbeats 1800000
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open udH (diagonalTop u0H uAiV)
open ucF (cut)
open scoped BigOperators
def diagonalWidth (s J d:ℕ):=diagonalTop s d+1-cut J d
private abbrev ShearBlock (s J:ℕ):=
 {a:Fin (s+1) × Fin 2 × Fin (J/2+1) //
  a.1.val+a.2.1.val<=s/\2*a.2.2.val+a.2.1.val<=J}
private abbrev GradeBlock (s J:ℕ):=Σ d:Fin (J+s+1),Fin (diagonalWidth s J d.val)
private def uDK8 (s J:ℕ) (hs:0< s):ShearBlock s J ≃ GradeBlock s J where
 toFun a:=by
  let k:=a.val.1.val
  let r:=a.val.2.1.val
  let i:=a.val.2.2.val
  let d:=k+r+2*i
  have ok:=a.property
  change k+r<=s/\2*i+r<=J at ok
  have hr:r<2:=a.val.2.1.isLt
  have eq:(d-k)%2=r:=by dsimp[d];omega
  have kd:k<=d:=by dsimp[d];omega
  have top:=(u0H hs).mpr ⟨kd,eq.symm ▸ ok.1⟩
  have lo:cut J d<=k:=by unfold cut;dsimp[d];omega
  refine ⟨⟨d,?_⟩,⟨k-cut J d,?_⟩⟩
  ·dsimp[d]
   omega
  ·change k-cut J d< diagonalTop s d+1-cut J d
   omega
 invFun a:=by
  let d:=a.1.val
  let k:=cut J d+a.2.val
  let r:=(d-k)%2
  let i:=(d-k)/2
  have hh:=a.2.isLt
  change a.2.val< diagonalTop s d+1-cut J d at hh
  have kt:k<=diagonalTop s d:=by dsimp[k];omega
  obtain ⟨kd,kr⟩:=(u0H hs).mp kt
  change k+r<=s at kr
  have hr:r<2:=Nat.mod_lt _ (by decide)
  have eq:k+r+2*i=d:=by dsimp[r,i];omega
  have hj:2*i+r<=J:=by
   have h:d-J<=k:=by change cut J d<=k;dsimp[k];omega
   omega
  exact ⟨(⟨k,by omega⟩,⟨r,hr⟩,⟨i,by omega⟩),kr,hj⟩
 left_inv a:=by
  obtain ⟨⟨k,r,i⟩,p⟩:=a
  apply Subtype.ext
  let d:=k.val+r.val+2*i.val
  have hlo:cut J d<=k.val:=by
   have h:=p.2
   change 2*i.val+r.val<=J at h
   unfold cut
   dsimp[d]
   omega
  have he:cut J d+(k.val-cut J d)=k.val:=by omega
  have rr:=r.isLt
  apply Prod.ext
  ·exact Fin.ext he
  ·apply Prod.ext
   ·apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))%2=r.val
    rw[he]
    dsimp[d]
    omega
   ·apply Fin.ext
    change (d-(cut J d+(k.val-cut J d)))/2=i.val
    rw[he]
    dsimp[d]
    omega
 right_inv a:=by
  obtain ⟨d,k⟩:=a
  let x:=cut J d.val+k.val
  have h:=k.isLt
  change k.val< diagonalTop s d.val+1-cut J d.val at h
  have ht:x<=diagonalTop s d.val:=by dsimp[x];omega
  have kh:=(u0H hs).mp ht
  have e:x+(d.val-x)%2+2*((d.val-x)/2)=d.val:=by omega
  apply Sigma.ext
  ·exact Fin.ext e
  ·apply (Fin.heq_ext_iff (congrArg (diagonalWidth s J) e)).mpr
   change x-cut J (x+(d.val-x)%2+2*((d.val-x)/2))=k.val
   rw[e]
   dsimp[x]
   omega
private theorem uBho {M:Type} [AddCommMonoid M] (s J:ℕ) (f:ℕ->ℕ->ℕ->M):
 (∑ k:Fin (s+1),∑ r:Fin 2,∑ i:Fin (J/2+1),f k.val r.val i.val)=
  ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i:=by
 have inner (k r:ℕ):=Fin.sum_univ_eq_sum_range (f k r) (J/2+1)
 have mid (k:ℕ):=Fin.sum_univ_eq_sum_range
  (fun r=> ∑ i∈Finset.range (J/2+1),f k r i) 2
 simp_rw[inner,mid]
 exact Fin.sum_univ_eq_sum_range (fun k:ℕ=>
  ∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),f k r i) (s+1)
theorem uDLA {M:Type} [AddCommMonoid M] (s J:ℕ) (hs:0< s) (f:ℕ->ℕ->M):
 (∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r<=s/\2*i+r<=J then f (k+r+2*i) k else 0)=
 ∑ d∈Finset.range (J+s+1),∑ k∈Finset.range (diagonalWidth s J d),f d (cut J d+k):=by
 classical
 rw[<-uBho]
 have e:=Fintype.sum_equiv (uDK8 s J hs)
  (fun t:ShearBlock s J=> f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)
  (fun t:GradeBlock s J=> f t.1.val (cut J t.1.val+t.2.val))
  (fun t=> by
   have hh:=t.property.2
   have h:cut J (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val)<=t.val.1.val:=by unfold cut;omega
   let d:=t.val.1.val+t.val.2.1.val+2*t.val.2.2.val
   change f d t.val.1.val=f d (cut J d+(t.val.1.val-cut J d))
   rw[Nat.add_sub_of_le h])
 rw[Fintype.sum_sigma] at e
 have old:(∑ t:ShearBlock s J,f (t.val.1.val+t.val.2.1.val+2*t.val.2.2.val) t.val.1.val)=
  ∑ t:Fin (s+1) × Fin 2 × Fin (J/2+1),
   if t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J
   then f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val else 0:=by
  rw[<-Finset.sum_filter]
  simpa only [Finset.subtype_univ] using Finset.sum_subtype_eq_sum_filter (s:=Finset.univ)
   (p:=fun t:Fin (s+1) × Fin 2 × Fin (J/2+1)=> t.1.val+t.2.1.val<=s/\2*t.2.2.val+t.2.1.val<=J)
   (fun t=> f (t.1.val+t.2.1.val+2*t.2.2.val) t.1.val)
 rw[old] at e
 simp only[Fintype.sum_prod_type,Prod.fst,Prod.snd,Sigma.fst,Sigma.snd] at e
 rw[Fin.sum_univ_eq_sum_range
  (fun d=> ∑ k:Fin (diagonalWidth s J d),f d (cut J d+k)) (J+s+1)] at e
 have inner (d:ℕ):=Fin.sum_univ_eq_sum_range (fun k=> f d (cut J d+k)) (diagonalWidth s J d)
 simp_rw[inner] at e
 exact e
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open scoped BigOperators
set_option maxHeartbeats 1800000
def rectangleCharge (w tau J d k:ℕ):ℤ:=(w:ℤ)*d-k+tau*cut J d
def rectangleSeed (q T J h d:ℕ):ℤ:=(T:ℤ)+1-q*d-h*cut J d
def rectangleDimension (w W s q T J tau h:ℕ) (rounding:ℤ):ℤ:=
 ∑ k∈Finset.range (s+1),∑ r∈Finset.range 2,∑ i∈Finset.range (J/2+1),
  if k+r<=s/\2*i+r<=J then
   ((W:ℤ)+rounding-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
  else 0
private theorem uBcD (w tau J k r i:ℕ) (hw:1< w):
 (flatCharge w tau J (k,r,i,0):ℤ)=rectangleCharge w tau J (k+r+2*i) k:=by
 have w1:1<=w:=hw.le
 unfold flatCharge rectangleCharge grade
 push_cast [Nat.cast_sub w1]
 rw[show k+(2*i+r)=k+r+2*i by omega]
 ring
theorem ufl (w W s q T J tau h:ℕ) (hw:1< w)
 (spatialRoom:w*(J+s)+tau*s<=W) (seedRoom:q*(J+s)+h*s<=T+1):
 rectangleDimension w W s q T J tau h 1<=2*(gradedCount w W s q T J tau h:ℤ)/\
 2*(gradedCount w W s q T J tau h:ℤ)<=rectangleDimension w W s q T J tau h 2:=by
 classical
 unfold rectangleDimension gradedCount
 simp only[Nat.cast_sum,Nat.cast_mul,Finset.mul_sum]
 have bound (k r i:ℕ):
  (if k+r<=s/\2*i+r<=J then
   ((W:ℤ)+1-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
   else 0)<=
   2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r)))/\
  2*((flatWidth w W s J tau k r i:ℤ)*seedWidth q T J h (k+(2*i+r)))<=
   (if k+r<=s/\2*i+r<=J then
   ((W:ℤ)+2-rectangleCharge w tau J (k+r+2*i) k)*rectangleSeed q T J h (k+r+2*i)
   else 0):=by
  by_cases valid:k+r<=s/\2*i+r<=J
  ·let d:=k+r+2*i
   have gradeEq:k+(2*i+r)=d:=by dsimp[d];omega
   have du:d<=J+s:=by dsimp[d];omega
   have eu:cut J d<=s:=by unfold cut;omega
   have wbase:k*(w-1)+r*w+2*i*w<=w*d:=by
    have hk:=Nat.mul_le_mul_left k (Nat.sub_le w 1)
    dsimp[d]
    rw[mul_add,mul_add,mul_comm w k,mul_comm w r,mul_comm w (2*i)]
    exact Nat.add_le_add_right (Nat.add_le_add_right hk _) _
   have wlim:flatCharge w tau J (k,r,i,0)<=W:=by
    unfold flatCharge grade
    rw[gradeEq]
    simp only[mul_zero,add_zero]
    exact (Nat.add_le_add wbase le_rfl).trans
     ((Nat.add_le_add (Nat.mul_le_mul_left w du) (Nat.mul_le_mul_left tau eu)).trans spatialRoom)
   have sl:q*d+h*cut J d<=T+1:=
    (Nat.add_le_add (Nat.mul_le_mul_left q du) (Nat.mul_le_mul_left h eu)).trans seedRoom
   have s1:q*d<=T+1:=by omega
   have s2:h*cut J d<=T+1-q*d:=by omega
   have seedEq:(seedWidth q T J h d:ℤ)=rectangleSeed q T J h d:=by
    unfold seedWidth rectangleSeed
    push_cast [Nat.cast_sub s1,Nat.cast_sub s2]<;>rfl
   have seedNon:0<=rectangleSeed q T J h d:=by rw[<-seedEq];exact Int.ofNat_zero_le _
   have fOn:k+r<=s/\2*i+r<=J/\flatCharge w tau J (k,r,i,0)<=W:=
    ⟨valid.1,valid.2,wlim⟩
   simp only[ite_eq_left valid,flatWidth,ite_eq_left fOn,gradeEq,seedEq,<-mul_assoc]
   have exactC:=uBcD w tau J k r i hw
   have rem:((W-flatCharge w tau J (k,r,i,0):ℕ):ℤ)=W-rectangleCharge w tau J d k:=by
    rw[Nat.cast_sub wlim,exactC]
   have a:((W:ℤ)+1-rectangleCharge w tau J d k)<=2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ):=by
    omega
   have b:2*((W-flatCharge w tau J (k,r,i,0))/2+1:ℕ)<=((W:ℤ)+2-rectangleCharge w tau J d k):=by
    omega
   exact ⟨mul_le_mul_of_nonneg_right a seedNon,mul_le_mul_of_nonneg_right b seedNon⟩
  ·have off: ¬(k+r<=s/\2*i+r<=J/\flatCharge w tau J (k,r,i,0)<=W):=
    fun h0=> valid ⟨h0.1,h0.2.1⟩
   simp[valid,flatWidth,off]
 constructor <;>
  apply Finset.sum_le_sum<;>intro k _ <;>
  apply Finset.sum_le_sum<;>intro r _ <;>
  apply Finset.sum_le_sum<;>intro i _
 ·exact (bound k r i).1
 ·exact (bound k r i).2
end ProximityPrize.SubmissionBinaryLower.udR
end
section
namespace ProximityPrize.SubmissionBinaryLower.udR
open ucF
open udH (diagonalTop u0H)
open scoped BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 5000
def usn (s J d:ℕ):ℕ:=
 cut J d*diagonalWidth s J d+diagonalWidth s J d*(diagonalWidth s J d-1)/2
def uqr (w s J d:ℕ):ℕ:=
 w*d*diagonalWidth s J d-usn s J d
def ukP (w s J d:ℕ):Fin 8->ℕ:=
 let n:=diagonalWidth s J d
 let e:=cut J d
 let c:=uqr w s J d
 ![n,d*n,e*n,c,d*c,e*c,e*d*n,e*e*n]
def affineMoments (w s J len:ℕ):Fin 8->ℕ:=
 ∑ d∈Finset.range len,ukP w s J d
private theorem uBOj (s J d:ℕ):
 (∑ k∈Finset.range (diagonalWidth s J d),(cut J d+k))=usn s J d:=by
 unfold usn
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,
  Finset.sum_range_id,mul_comm (diagonalWidth s J d) (cut J d)]
private theorem uCOH (w s J d:ℕ) (hw:1<=w) (hs:0< s):
 usn s J d<=w*d*diagonalWidth s J d:=by
 rw[<-uBOj]
 calc
  _<=∑ _k∈Finset.range (diagonalWidth s J d),w*d:=by
   apply Finset.sum_le_sum
   intro k hk
   have hi:=Finset.mem_range.mp hk
   unfold diagonalWidth at hi
   have kt:cut J d+k<=diagonalTop s d:=by omega
   exact ((u0H hs).mp kt).1.trans (Nat.le_mul_of_pos_left _ hw)
  _=_:=by simp only[Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id];ring
theorem uDGn (w W s q T J tau h:ℕ) (a:ℤ) (hw:1<=w) (hs:0< s):
 rectangleDimension w W s q T J tau h a=
 ∑ d∈Finset.range (J+s+1),
  (((W:ℤ)+a)*diagonalWidth s J d-uqr w s J d-(tau:ℤ)*cut J d*diagonalWidth s J d)*
   rectangleSeed q T J h d:=by
 unfold rectangleDimension
 rw[uDLA s J hs
  (fun d k=> ((W:ℤ)+a-rectangleCharge w tau J d k)*rectangleSeed q T J h d)]
 apply Finset.sum_congr rfl
 intro d _
 rw[<-Finset.sum_mul]
 congr 1
 have idx:=congrArg (fun z:ℕ=> (z:ℤ)) (uBOj s J d)
 push_cast at idx
 have up:=uCOH w s J d hw hs
 have C:(uqr w s J d:ℤ)=
  (w:ℤ)*d*diagonalWidth s J d-usn s J d:=by
  unfold uqr
  push_cast [Nat.cast_sub up]<;>rfl
 rw[C,<-idx]
 unfold rectangleCharge
 simp only[Nat.cast_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
  Finset.card_range,nsmul_eq_mul]
 ring
theorem ufm (w W s q T J tau h:ℕ) (a:ℤ) (hw:1<=w) (hs:0< s):
 let M:=affineMoments w s J (J+s+1)
 rectangleDimension w W s q T J tau h a=
  ((W:ℤ)+a)*(((T:ℤ)+1)*M 0-q*M 1-h*M 2) -
   ((T:ℤ)+1)*M 3+q*M 4+h*M 5 -
   tau*(((T:ℤ)+1)*M 2-q*M 6-h*M 7):=by
 rw[uDGn w W s q T J tau h a hw hs]
 dsimp only[affineMoments]
 simp only[Finset.sum_apply,Nat.cast_sum,Finset.mul_sum,<-Finset.sum_sub_distrib,<-Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro d _
 simp[ukP,rectangleSeed]
 ring
end ProximityPrize.SubmissionBinaryLower.udR
end
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (diagonalTop)
open ucF (cut)
noncomputable def earlyNumerator (w n:ℤ):Fin 8->ℤ:=
 ![12*n*(n+1),8*(n-1)*n*(n+1),0,4*(2*w-1)*(n-1)*n*(n+1),
  (2*w-1)*(n-1)*n*(n+1)*(3*n-2),0,0,0]
private theorem earlyIncrement (w s J d:ℕ) (hw:1<=w) (hs:d<=s) (hj:d<=J)
 (i:Fin 8):
 24*((ukP w s J d i:ℕ):ℤ)=
  earlyNumerator w ((d:ℤ)+1) i-earlyNumerator w d i:=by
 have cut0:cut J d=0:=Nat.sub_eq_zero_of_le hj
 have width:diagonalWidth s J d=d+1:=by
  simp[diagonalWidth,diagonalTop,min_eq_right hs,not_lt.mpr hs,cut0]
 have indices:usn s J d=d*(d+1)/2:=by
  simp[usn,cut0,width,Nat.mul_comm]
 have evenHalf:d*(d+1)/2*2=d*(d+1):=
  Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
 have smaller:d*(d+1)/2<=w*d*(d+1):=
  (Nat.div_le_self _ _).trans (by nlinarith [Nat.mul_le_mul_right (d*(d+1)) hw])
 have charge:2*(uqr w s J d:ℤ)=(2*(w:ℤ)-1)*d*(d+1):=by
  unfold uqr
  rw[width,indices,Nat.cast_sub smaller]
  push_cast
  have hh:=congrArg (fun k:ℕ=> (k:ℤ)) evenHalf
  push_cast at hh
  linear_combination -hh
 fin_cases i<;>simp[ukP,earlyNumerator,width,cut0] <;>
  first | (ring<;>done) | (linear_combination 12*charge<;>done) | linear_combination 12*(d:ℤ)*charge
theorem uB7w (w s J n:ℕ) (hw:1<=w) (hs:n<=s+1) (hj:n<=J+1)
 (i:Fin 8):
 24*((affineMoments w s J n i:ℕ):ℤ)=earlyNumerator w n i:=by
 induction n with
 | zero=>
  fin_cases i<;>simp[affineMoments,earlyNumerator]
 | succ n ih=>
  have step:=earlyIncrement w s J n hw (by omega) (by omega) i
  have prev:=ih (by omega) (by omega)
  have more:affineMoments w s J (n+1)=affineMoments w s J n+ukP w s J n:=by
   simp[affineMoments,Finset.sum_range_succ]
  rw[more,Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[step,prev]
theorem uel (w s J n:ℕ) (hw:1<=w) (hs:n<=s+1) (hj:n<=J+1)
 (v:Fin 8->ℕ) (hv: ∀ i,earlyNumerator w n i=24*(v i:ℤ)):
 affineMoments w s J n=v:=by
 funext i
 have both:=uB7w w s J n hw hs hj i
 rw[hv i] at both
 exact_mod_cast (by linarith only[both]:(affineMoments w s J n i:ℤ)=(v i:ℤ))
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
open scoped BigOperators
open udH (diagonalTop)
open ucF (cut)
noncomputable def doubleRow (w d e n:ℤ):Fin 8->ℤ:=
 let c:=2*w*d*n-2*e*n-n*(n-1)
 ![2*n,2*d*n,2*e*n,c,d*c,e*c,2*e*d*n,2*e*e*n]
theorem doubleMoment (w s J d:ℕ) (hw:1<=w) (i:Fin 8):
 2*((ukP w s J d i:ℕ):ℤ)=
  doubleRow w d (cut J d) (diagonalWidth s J d) i:=by
 let n:=diagonalWidth s J d
 let e:=cut J d
 have top:diagonalTop s d<=d:=(Nat.sub_le _ _).trans (Nat.min_le_right _ _)
 have eBound:e<=d:=Nat.sub_le _ _
 have room:n+e<=d+1:=by unfold n diagonalWidth e;omega
 have tri:n*(n-1)/2*2=n*(n-1):=by
  cases hn:n with
  | zero=> decide
  | succ k=>
   simp only[Nat.succ_sub_one]
   simpa [Nat.mul_comm] using Nat.div_mul_cancel (Nat.two_dvd_mul_add_one k)
 have indexBound:usn s J d<=w*d*n:=by
  change e*n+n*(n-1)/2<=w*d*n
  by_cases zero:n=0
  ·simp[zero]
  have rng:e+(n-1)<=d:=by omega
  have upper:=Nat.mul_le_mul_right n rng
  have more:=Nat.mul_le_mul_right (d*n) hw
  calc
   e*n+n*(n-1)/2<=e*n+n*(n-1):=Nat.add_le_add_left (Nat.div_le_self _ _) _
   _<=d*n:=by simpa only [Nat.add_mul,Nat.mul_comm n (n-1)] using upper
   _<=w*d*n:=by simpa only [Nat.one_mul,Nat.mul_assoc] using more
 have charge:2*(uqr w s J d:ℤ)=
  2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1):=by
  change 2*((w*d*n-usn s J d:ℕ):ℤ)=_
  rw[Nat.cast_sub indexBound]
  simp only[usn,Nat.cast_add,Nat.cast_mul]
  change 2*((w:ℤ)*d*n-((e:ℤ)*n+(↑(n*(n-1)/2):ℤ)))=
   2*(w:ℤ)*d*n-2*(e:ℤ)*n-(n:ℤ)*(n-1)
  by_cases hz:n=0
  ·simp[hz]
  have hh:((n*(n-1)/2:ℕ):ℤ)*2=(n:ℤ)*(n-1):=by
   have H:=congrArg (fun k:ℕ=> (k:ℤ)) tri
   simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (by omega:1<=n),Nat.cast_one] using H
  linear_combination -hh
 dsimp only[e,n] at charge
 fin_cases i<;>simp[ukP,doubleRow] <;>
  first | (ring<;>done) | (linear_combination charge<;>done) |
   (linear_combination (d:ℤ)*charge<;>done) | linear_combination (cut J d:ℤ)*charge
def cubicTotal (f:ℤ->ℤ) (k:ℤ):ℤ:=
 24*k*f 0+12*k*(k-1)*(f 1-f 0) +
 4*k*(k-1)*(k-2)*(f 2-2*f 1+f 0) +
 k*(k-1)*(k-2)*(k-3)*(f 3-3*f 2+3*f 1-f 0)
def rowLine (w d e n ds es ns x:ℤ):Fin 8->ℤ:=
 doubleRow w (d+ds*x) (e+es*x) (n+ns*x)
private theorem uBFK (w d e n ds es ns k:ℤ) (i:Fin 8):
 cubicTotal (fun x=> rowLine w d e n ds es ns x i) (k+1)=
 cubicTotal (fun x=> rowLine w d e n ds es ns x i) k+24*rowLine w d e n ds es ns k i:=by
 fin_cases i<;>simp[cubicTotal,rowLine,doubleRow]<;>ring
theorem uAqJ (w s J d j:ℕ) (b e n es ns:ℤ) (i:Fin 8) (hw:1<=w)
 (hd:(d:ℤ)=b+2*j) (he:(cut J d:ℤ)=e+es*j)
 (hn:(diagonalWidth s J d:ℤ)=n+ns*j):
 2*((ukP w s J d i:ℕ):ℤ)=rowLine w b e n 2 es ns j i:=by
 rw[doubleMoment w s J d hw i]
 unfold rowLine
 rw[<-hd,<-he,<-hn]
theorem momentsNext (w s J a:ℕ):
 affineMoments w s J (a+1)=affineMoments w s J a+ukP w s J a:=by
 simp[affineMoments,Finset.sum_range_succ]
theorem pairInterval (w s J a k:ℕ) (e0 n0 e1 n1 es ns:ℤ) (i:Fin 8)
 (h0: ∀ j< k,2*((ukP w s J (a+2*j) i:ℕ):ℤ)=
  rowLine w a e0 n0 2 es ns j i)
 (h1: ∀ j< k,2*((ukP w s J (a+2*j+1) i:ℕ):ℤ)=
  rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i):
 48*((affineMoments w s J (a+2*k) i:ℕ):ℤ)=
 48*((affineMoments w s J a i:ℕ):ℤ) +
  cubicTotal (fun j=> rowLine w a e0 n0 2 es ns j i) k +
  cubicTotal (fun j=> rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k:=by
 induction k with
 | zero=> simp[cubicTotal]
 | succ k ih=>
  have base:=ih (fun j h=> h0 j (by omega)) (fun j h=> h1 j (by omega))
  have evenRow:=h0 k (by omega)
  have oddRow:=h1 k (by omega)
  have evenDelta:=uBFK w a e0 n0 2 es ns k i
  have oddDelta:=uBFK w ((a:ℤ)+1) e1 n1 2 es ns k i
  rw[show a+2*(k+1)=a+2*k+1+1 by omega,momentsNext,Pi.add_apply,Nat.cast_add,
   momentsNext w s J (a+2*k),Pi.add_apply,Nat.cast_add,Nat.cast_succ]
  linarith only[base,evenRow,oddRow,evenDelta,oddDelta]
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.udR
theorem udB (w s J a k:ℕ) (e0 n0 e1 n1 es ns:ℤ)
 (hw:1<=w) (v0 v1:Fin 8->ℕ) (hbase:affineMoments w s J a=v0)
 (h0: ∀ j< k,(ucF.cut J (a+2*j):ℤ)=e0+es*j/\
  (diagonalWidth s J (a+2*j):ℤ)=n0+ns*j)
 (h1: ∀ j< k,(ucF.cut J (a+2*j+1):ℤ)=e1+es*j/\
  (diagonalWidth s J (a+2*j+1):ℤ)=n1+ns*j)
 (hv: ∀ i,48*(v0 i:ℤ)+cubicTotal (fun j=> rowLine w a e0 n0 2 es ns j i) k +
  cubicTotal (fun j=> rowLine w ((a:ℤ)+1) e1 n1 2 es ns j i) k=48*(v1 i:ℤ)):
 affineMoments w s J (a+2*k)=v1:=by
 funext i
 have h:=pairInterval w s J a k e0 n0 e1 n1 es ns i
  (fun j hj=> uAqJ _ _ _ _ j _ _ _ _ _ i hw (by omega) (h0 j hj).1 (h0 j hj).2)
  (fun j hj=> uAqJ _ _ _ _ j _ _ _ _ _ i hw (by omega) (h1 j hj).1 (h1 j hj).2)
 rw[hbase,hv i] at h
 exact_mod_cast (by linarith only[h]:(affineMoments w s J (a+2*k) i:ℤ)=(v1 i:ℤ))
end ProximityPrize.SubmissionBinaryLower.udR
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open ucK uck ucz ubo ujb
section
open udC ukL ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R]
theorem urR {w W WF s q T H J:ℕ}
 (hw:1< w) (hs:1<=s)
 (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
 (regularSites:Finset I) (depth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
 (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (mark: ∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (kreg: ∀ r,k (reg r)=2)
 (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (u:Global K w W s q T) (v:Aux K m k s 1 q T H)
 (proper:resultant F (source q T u) 1 s≠0)
 (qcap:(resultant F (source q T u) 1 s).natDegree<=J+4*s)
 (primary: ∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
  localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i))
 (regTests: ∀ r,∀ l< br r,∀ j,2*m (reg r)+3*s<=2*l+j->j<=J+4*s->
  ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)
 (L:E->Fibre K)
 (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
  (X:Fibre K)^(er r)*L r)
 (exTests: ∀ r,remainderConditions (localized (x (ex r)) (y (ex r)) fc)
  ((X:Fibre K)^(er r)) (L r) (be r) (ug8.localSource (x (ex r)) (y (ex r)) u)):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈fits↔P.eval (x i)=(y i).eval z)->
   W<(∑ i,if i∈fits then 2*m i else 2*b i)->
   BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 classical
 let G:=source q T u
 let Q:=resultant F G 1 s
 have hw0:0< w:=by omega
 obtain ⟨Gi,Gs,Gw,Gz⟩:=unI hw0 u
 have Ftop:F.coeff 1≠0:=by rw[<-slope,coeff_natDegree];exact leadingCoeff_ne_zero.mpr irr.ne_zero
 have ordR (i:I):OrdGE Q (x i) (y i) (resultantOrder (m i) (k i) s):=by
  change OrdGE (resultant F G 1 s) (x i) (y i) _
  rw[heq]
  have p:=u2Y hw0 hs (x i) (y i) fc (decode (width q T) u)
   (decode (localWidth q (T-H)) (v i)) (heq ▸ Ftop) (ord i) (primary i)
  simpa only [G,source,resultantOrder] using p
 have regOrd (r:R):OrdGE Q (x (reg r)) (y (reg r)) (2*m (reg r)+3*s):=by
  simpa only [resultantOrder,kreg r,show (2:ℕ)≠0 by decide,ite_eq_right,ite_false,
   show (2*2-1:ℕ)=3 from rfl,Nat.mul_comm s 3] using ordR (reg r)
 have loc (i:I) (hi:i∈regularSites):
  C ((X:(Polynomial K)[X])-C (C (x i)))^(2*depth)∣Q:=by
  obtain ⟨r,hr,hb⟩:=cover i hi
  rw[<-hr,<-hb]
  apply ut1.u5O F G (x (reg r)) (y (reg r)) (m (reg r)) (br r) s J
   slope.le Gs inv Gi _ qcap (regOrd r) (regTests r)
  rintro ⟨a,h⟩
  exact regF r (by simp[evalXAt,h])
 obtain ⟨excluded,loss,zcap,_,captures⟩:=uBXM hw hs x y reg ex k m b br be er
  mark fc F heq height irr slope inv quartic ord kreg regF u v proper qcap primary regTests L exForm exTests
 obtain ⟨Q',qn,eq⟩:=factored x regularSites depth Q proper loc
 have ln:=loc_ne x regularSites depth
 have qp:Q'.natDegree<=J+4*s:=by
  change Q.natDegree<=J+4*s at qcap
  rw[eq,natDegree_mul ln qn] at qcap
  omega
 have weight:ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1)):=by
  have h:ubm Q w<=W+s*(WF-(w-1)):=by
   simpa only [one_mul] using
    uu4 F G w WF W 1 s fweight Gw (by simpa using hwf)
  rw[eq,uwM _ _ _ ln qn,uAQC,add_comm] at h
  exact h
 refine ⟨Q',excluded,qn,qp,loss,u8K Q _ Q' proper eq _ zcap,weight,?_,?_⟩
 ·intro i
  have hr:=uAWp x regularSites depth i (y i) Q Q' qn eq
  have ho:resultantOrder (m i) (k i) s<=lineOrd Q (x i) (y i):=
   (ordGE_iff proper _ _ _).mp (ordR i)
  omega
 ·intro z hz P fits pd onF agree load
  have load':W<(∑ i,if P.eval (x i)=(y i).eval z then 2*m i else 2*b i):=by
   refine load.trans_le (Finset.sum_le_sum ?_)
   intro i _
   by_cases h:i∈fits
   ·simp only[ite_eq_left h,ite_eq_left ((agree i).mp h),le_refl]
   ·simp only[ite_eq_right h,ite_eq_right (fun e=> h ((agree i).mpr e)),le_refl]
  have root:BCHKSSubstitutionVanish.triEval Q z P=0:=captures z hz P pd onF load'
  rw[eq,uiw.u89] at root
  exact (mul_eq_zero.mp root).resolve_left (curve_ne x regularSites depth z P)
end
section
open udC ukL ueF ucV BCHKSSubstitutionVanish
open scoped BigOperators Classical
set_option maxHeartbeats 1950000
set_option maxRecDepth 5500
local notation (priority := high) "X" => Polynomial.X
open udR ucF uby
open ucT.Weighted umc up3
variable {K:Type} [Field K] [CharP K 2] {I R E:Type*} [Fintype I] [DecidableEq I] [Fintype R] [Fintype E]
private theorem uCIY (n:ℕ) (h:n<=5):
 Bounds ((X:Fibre K)^n) 0 5 0:=by
 have o:ukd.Series (locW:LocalPoly (Polynomial K)) 0 1 0:=
  ukd.ordinate
 have b:=(o.pow n) 0
 change Bounds (((Polynomial.C (X:Fibre K))^n).coeff 0) _ _ _ at b
 rw[<-map_pow,coeff_C_zero] at b
 exact b.mono (by simp) (by simpa using h) (by simp)
theorem upP {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
 (x:I↪K) (y:I->K[X]) (reg:R->I) (ex:E->I)
 (regularSites:Finset I) (depth:ℕ)
 (k m b:I->ℕ) (br:R->ℕ) (be er:E->ℕ)
 (cover: ∀ i∈regularSites,∃ r,reg r=i/\br r=depth)
 (mark: ∀ i,b i≠0->
  (∃ r:R,reg r=i/\br r=b i)\/(∃ r:E,ex r=i/\be r=b i))
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (irr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (fweight:wdeg w F<=WF) (hwf:w-1<=WF)
 (quartic:(F.coeff 1).natDegree=4)
 (ord: ∀ i,twOrdGE (localized (x i) (y i) fc) (k i))
 (fdeg: ∀ j,(F.coeff j).natDegree<=5)
 (hirrK:Irreducible (liftCRat F))
 (exactOrd: ∀ i,∃ a b,a+b=k i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (hy: ∀ i,(y i).natDegree<=q)
 (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
 (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
 (kreg: ∀ r,k (reg r)=2)
 (regF: ∀ r,evalXAt (F.coeff 1) (x (reg r))≠0)
 (L:E->Fibre K) (db:E->ℕ)
 (hd: ∀ i,db i<=JB) (hLne: ∀ i,L i≠0)
 (er5: ∀ i,er i<=5) (hL: ∀ i,Bounds (L i) 0 (db i) H)
 (exForm: ∀ r,(localized (x (ex r)) (y (ex r)) fc).coeff 0=
  (X:Fibre K)^(er r)*L r)
 (surplus:(∑ i,Fintype.card (Seeds (m i) s q T))+
  (∑ r:R,Fintype.card (ubo.Tests (m (reg r)) s (br r) J (T+s*H)))+
  Fintype.card (ExceptionalRows E s JB T H be)+
  Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
   (∑ i,Fintype.card (Seeds (m i-k i) (s-1) q (T-H)))+
   Fintype.card (ExceptionalColumns E s JB T H be db)):
 ∃ (Q':BiPoly (Polynomial K)) (excluded:Finset K),Q'≠0/\Q'.natDegree<=J+4*s/\
  excluded.card<=Fintype.card R*H/\
  (∀ j a,((Q'.coeff j).coeff a).natDegree<=T+s*H)/\
  ubm Q' w+2*depth*regularSites.card<=W+s*(WF-(w-1))/\
  (∀ i,resultantOrder (m i) (k i) s<=
   lineOrd Q' (x i) (y i)+(if i∈regularSites then 2*depth else 0))/\
  ∀ z∉excluded,∀ (P:K[X]) (fits:Finset I),P.natDegree<=w->evalContact (ubu F z) P=0->
   (∀ i,i∈fits↔P.eval (x i)=(y i).eval z)->
   W<(∑ i,if i∈fits then 2*m i else 2*b i)->
   BCHKSSubstitutionVanish.triEval Q' z P=0:=by
 obtain ⟨u,v,proper,capG,primary,rtests,etests⟩:=uCPQ hw hs hH hJB x y hy k m reg ex br be
  fc F heq height irr slope inv hirrK d dn dp cap fdeg ord exactOrd (fun i=> (X:Fibre K)^er i) L db hd hLne
  (fun i=> uCIY (er i) (er5 i)) hL surplus
 have gs:=(unI ((by decide:0<1).trans hw) u).2.1
 have bound:(resultant F (source q T u) 1 s).natDegree<=J+4*s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) F (source q T u) s J slope gs cap.le capG
 exact urR hw hs x y reg ex regularSites depth k m b br be er cover mark
  fc F heq height irr slope inv fweight hwf quartic ord kreg regF u v proper bound primary rtests L exForm etests
end
end ProximityPrize.SubmissionBinaryLower.uda
namespace ProximityPrize.SubmissionBinaryLower.udH
open Polynomial ubi ubw uck ucz
open ucK ueS ubo ukq
open scoped Classical BigOperators
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
theorem udb (m s q T:ℕ) (room:q*(s+2*m)<=T+1):
 Fintype.card (Seeds m s q T)+q*localMoment m s=rankKerD m s*(T+1):=by
 have card:Fintype.card (Seeds m s q T)=
  ∑ e:LocalBasisIdx m s,(T+1-q*localWeight e.val):=by
  simp only[Seeds,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro e _
  exact Fintype.card_fin _
 rw[<-uAUn,card]
 rw[Finset.mul_sum,<-Finset.sum_add_distrib]
 calc
  _=∑ _e:LocalBasisIdx m s,(T+1):=by
   apply Finset.sum_congr rfl
   intro e _
   exact Nat.sub_add_cancel ((Nat.mul_le_mul_left q (unw.uAUm m s e)).trans room)
  _=_:=by simp[nsmul_eq_mul,u3v,uAqH,Nat.cast_id]
noncomputable def feeRows (m s b J:ℕ):ℕ:=b*(J+s-2*m+1)+b*(b-1)
end ProximityPrize.SubmissionBinaryLower.udH
section
namespace ProximityPrize.SubmissionBinaryLower.uda
open Polynomial ubi ubw ucq
open uck uf8 ucK ucz
open uoH ueF
open udC hiding Aux
open ug8 ukL umH urJ
open ucV uf4 udR ucF uby
open udH (BadRows)
open scoped Classical BigOperators
set_option maxHeartbeats 3500000
set_option maxRecDepth 5500
variable {K:Type} [Field K] [CharP K 2] {I R B:Type*} [Fintype I] [Fintype R] [Fintype B]
private theorem tightCompanion47 {w W WF s q T H J JB:ℕ}
 (hw:1< w) (hs:1<=s) (hH:H<=T) (hJB:W/(w-1)<=JB\/J+s<=JB)
 (x:I->K) (y:I->K[X]) (hy:∀ i,(y i).natDegree<=q)
 (orders primaryOrder:I->ℕ) (reg:R->I) (bad:B->I) (regularDepth regularPrimary:R->ℕ) (exceptionalDepth:B->ℕ)
 (fc:KerDIdx w WF 1->K[X]) (F:ContactPoly (Polynomial K))
 (heq:F=∑ e,cC (fc e)*ucS e.1) (height:mixed q F<=H)
 (hirr:Irreducible F) (slope:F.natDegree=1) (inv:contactDeriv F=0)
 (hirrK:Irreducible (liftCRat F))
 (d:K[X][X]) (dn:d≠0) (dp:(line d d.derivative).IsPrimitive)
 (cap:(changedOrdinate (shearRatio d) F).natDegree=4)
 (fdeg:∀ j,(F.coeff j).natDegree<=5)
 (ord:∀ i,twOrdGE (localized (x i) (y i) fc) (orders i))
 (exactOrd:∀ i,∃ a b,a+b=orders i/\twCoeff (localized (x i) (y i) fc) a b≠0)
 (a L:B->Fibre K) (db:B->ℕ)
 (hd:∀ i,db i<=JB) (hLne:∀ i,L i≠0)
 (ha:∀ i,Bounds (a i) 0 5 0) (hL:∀ i,Bounds (L i) 0 (db i) H)
 (surplus:(∑ i,Fintype.card (Seeds (primaryOrder i) s q T))+
  (∑ r,Fintype.card (ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)))+
  Fintype.card (ExceptionalRows B s JB T H exceptionalDepth)+
  Fintype.card (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F) (J-4) d.natDegree (seedDegree d)) <
  Fintype.card (GradedSlots w W s q T J d.natDegree (seedDegree d))+
   (∑ i,Fintype.card (Seeds (primaryOrder i-orders i) (s-1) q (T-H)))+
   Fintype.card (ExceptionalColumns B s JB T H exceptionalDepth db)) :
 ∃ (u:Global K w W s q T) (v:Aux K primaryOrder orders s 1 q T H),
  resultant F (source q T u) 1 s≠0/\(changedOrdinate (shearRatio d) (source q T u)).natDegree<=J/\
  (∀ i,twOrdGE (localized (x i) (y i) (decode (width q T) u)-
   localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (primaryOrder i))/\
  (∀ r:R,∀ l< regularDepth r,∀ j,2*regularPrimary r+3*s<=2*l+j->j<=J+4*s->
   ((ubo.phi F (x (reg r)) (y (reg r)) u).coeff j).coeff (2*l)=0)/\
  (∀ r:B,remainderConditions (localized (x (bad r)) (y (bad r)) fc) (a r) (L r) (exceptionalDepth r)
   (localSource (x (bad r)) (y (bad r)) u)):=by
 classical
 let U:=GradedSlots w W s q T J d.natDegree (seedDegree d)->K
 let V:=Aux K primaryOrder orders s 1 q T H
 let C:=ExceptionalColumns B s JB T H exceptionalDepth db->K
 let bx:=x ∘ bad
 let byv:=y ∘ bad
 let bf (r:B):=localized (bx r) (byv r) fc
 let L₁ : (U×V)→ₗ[K](Global K w W s q T×V):=
  ((gradedNative d w W s q T J).comp (LinearMap.fst K U V)).prod (LinearMap.snd K U V)
 let sourceRead:=(gradedNative d w W s q T J).comp
  ((LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C))
 let primaryRows:=(primary primaryOrder orders x y fc).comp
  (L₁.comp (LinearMap.fst K (U×V) C))
 let regularRows:((U×V)×C)→ₗ[K]((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K):=
  LinearMap.pi (fun i =>
   (ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H)).comp sourceRead)
 let zread (i:B):C→ₗ[K] ACols K s JB T H (db i) (exceptionalDepth i):=
  LinearMap.pi fun j => LinearMap.pi fun t => LinearMap.proj ⟨i,j,t⟩
 let btests (i:B):((U×V)×C)→ₗ[K] Eqs K s JB T H (exceptionalDepth i):=
  (ug8.tests (bf i) (a i) (L i) (localSource (bx i) (byv i))).comp
   (sourceRead.prod ((zread i).comp (LinearMap.snd K (U×V) C)))
 let BRows:((U×V)×C)→ₗ[K](ExceptionalRows B s JB T H exceptionalDepth->K):=
  LinearMap.pi fun r => (LinearMap.proj r.2.2).comp ((LinearMap.proj r.2.1).comp (btests r.1))
 let rows:=primaryRows.prod (regularRows.prod BRows)
 have bz (uvz:(U×V)×C) (h:BRows uvz=0) (i:B):btests i uvz=0:=by
  funext j t
  exact congrFun h ⟨i,j,t⟩
 let out:=(LinearMap.fst K U V).comp (LinearMap.fst K (U×V) C)
 have hw0:0< w:=by omega
 have hfc:=heq ▸ height
 have hf r j:Bounds ((bf r).coeff (j+1)) (3*(j+1)) 5 H:=
  uAHy (by omega) _ _ (hy (bad r)) fc F heq height fdeg j
 have unique:∀ u,rows u=0->out u=0->u=0:=by
  rintro ⟨⟨u,v⟩,z⟩ eq eu
  have p:primary primaryOrder orders x y fc (gradedNative d w W s q T J u,v)=0:=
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
   change ug8.tests (bf i) (a i) (L i) g
    (sourceRead ((u,v),z),zread i z)=0 at et
   rw[e] at et
   have hG (j:ℕ):Bounds ((g 0).coeff j) (s+3*j) JB T:=by
    simp only[map_zero,coeff_zero]
    exact (in_box _ _ _ _).mp (Submodule.zero_mem _)
   have h:=ug8.unique_aux (bf i) (a i) (L i) g (0,zread i z)
    hH (hd i) (hLne i) (hf i) (ha i) (hL i) hG et g.map_zero
   exact congrFun (congrFun h j) t
  simp[eu,vz,zz]
 have sz :
  Module.finrank K (Rows K primaryOrder s q T ×
   (((r:R)->ubo.TightTests (regularPrimary r) s (regularDepth r) J q (T+s*H)->K)×(ExceptionalRows B s JB T H exceptionalDepth->K)))+
   Module.finrank K (GradedSlots w (W-wdeg w F) (s-1) q (T-mixed q F)
    (J-4) d.natDegree (seedDegree d)->K)<Module.finrank K ((U×V)×C):=by
  simp only[Rows,U,V,C,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype,
   Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.add_assoc,Nat.cast_id] using surplus
 obtain ⟨co,inj⟩:=uAFj dn dp w W s q T J hw F hirr.ne_zero slope inv cap
 obtain ⟨⟨⟨u,v⟩,z⟩,zero,notBad⟩:=uAEv rows out _ co inj unique sz
 let U':=gradedNative d w W s q T J u
 have hp:primary primaryOrder orders x y fc (U',v)=0:=congrArg Prod.fst zero
 have proper:=uAFk dn dp w W s q T J hw F hirr hirrK slope inv u notBad
 have cap':=(u4c dn dp w W s q T J hw u).2.2.2.2
 have r:=u8S dn dp w W s q T J hw u
 refine ⟨U',v,r.symm ▸ proper,r.symm ▸ cap',?_,?_,?_⟩
 ·exact uyy primaryOrder orders x y fc hw0 hs hH hy hfc (U',v) hp
 ·have er:regularRows ((u,v),z)=0:=congrArg (fun p => p.2.1) zero
  intro i l hl j lo hi
  have eo:ubo.uACT F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J (T+s*H) U'=0:=
   congrFun er i
  exact ubo.uAms F (x (reg i)) (y (reg i)) (regularPrimary i) (regularDepth i) J H hw0
   (hy (reg i)) height U' eo l j hl lo hi
 ·have eb:BRows ((u,v),z)=0:=congrArg (fun p => p.2.2) zero
  intro i
  have e:=bz ((u,v),z) eb i
  let g:=localSource (w:=w) (W:=W) (s:=s) (q:=q) (T:=T) (bx i) (byv i)
  change ug8.tests (bf i) (a i) (L i) g (U',zread i z)=0 at e
  have gr j:Bounds ((g U').coeff j) (s+3*j) JB T:=by
   rcases hJB with h | h
   ·exact (uAW8 hw (bx i) (byv i) (hy (bad i)) U' j).mono le_rfl h le_rfl
   ·exact (uBGB dn dp hw (bx i) (byv i) (hy (bad i)) u j).mono le_rfl h le_rfl
  exact ug8.detects (bf i) (a i) (L i) g (U',zread i z)
   hH (hd i) (hf i) (ha i) (hL i) gr e
end ProximityPrize.SubmissionBinaryLower.uda
end
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY Ndom)
open ubi ubw ucq ucZ
open ucK uck ucz udC ueF ueS
open ucb udR ucF uby
open uda ubY udo
open udH (udb feeRows diagonalTop)
open ucF (cut)
open udj (regular three)
open ueK (exceptional)
open ucg (count ueQ)
open ubx (A linePow)
open udD (G_val)
open ucu (exceptionalCount nativeExceptional)
open ucV (evalXAt lineOrd)
open ucT.Weighted (ubm)
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 34000
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
namespace CrossPayment47
open udR
structure Plan where
 b:ℕ
 s:ℕ
 r:ℕ
 u:ℕ
 x:ℕ
 J:ℕ
 T:ℕ
 W:ℕ
 D:ℕ
 cap:ℕ
 refund:ℕ
 L:ℕ
 U:ℕ
namespace Plan
variable (p:Plan)
def affineWeight (n m v e:ℤ):ℤ:=
 2*(p.b*1476740+p.r*(2097152-n-m-v-e)+p.u*v+p.x*e)-1
def part (M:Fin 8->ℕ) (q h:ℕ) (W tau T:ℤ):ℤ:=
 W*((T+1)*M 0-q*M 1-h*M 2)-(T+1)*M 3+q*M 4+h*M 5-
 tau*((T+1)*M 2-q*M 6-h*M 7)
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 part (affineMoments 1048575 p.s p.J (p.J+p.s+1)) q h (W+1) tau (p.T*q)
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 part (affineMoments 1048575 (p.s-1) (p.J-4) (p.J-4+(p.s-1)+1)) q h (W-WF+2) tau (p.T*q-H)
def localCost (q T H m k:ℕ):ℤ:=
 (rankKerD m p.s:ℤ)*(T+1)-q*localMoment m p.s-
 ((rankKerD (m-k) (p.s-1):ℤ)*((T:ℤ)-H+1)-q*localMoment (m-k) (p.s-1))
def groupedDebt (q H:ℕ) (n m v nr e:ℤ):ℤ:=
 let T:=p.T*q
 n*p.localCost q T H p.b 0+m*p.localCost q T H p.b 1+
 e*p.localCost q T H (p.b+p.x) 2+nr*p.localCost q T H (p.b+p.r) 2+
 v*p.localCost q T H (p.b+p.u) 3+
 nr*((feeRows (p.b+p.r) p.s p.r p.J:ℤ)*((T:ℤ)+p.s*H+1)-p.refund*q)+
 e*(p.L*((T:ℤ)+1)+p.U*H)
def rawMargin (q H h:ℕ) (t n m v e tau:ℤ):ℤ:=
 let W:=p.affineWeight n m v e
 p.sourcePart q h W tau-p.cofactorPart q H h W (t+5242874) tau-
  2*p.groupedDebt q H n m v (2097152-n-m-v-e) e
def Width (t n m v e tau:ℤ):Prop:=
 (1048575:ℤ)*(p.J+p.s)+p.s*tau<=p.affineWeight n m v e/\
 (1048575:ℤ)*((p.J-4:ℕ)+(p.s-1:ℕ))+(p.s-1:ℕ)*tau<=p.affineWeight n m v e-(t+5242874)
def Pass (q:ℕ) (t n m v e tau:ℤ):Prop:=
 p.Width t n m v e tau/\
 0<p.rawMargin q (5*q) 0 t n m v e tau/\
 0<p.rawMargin q (42*q) 0 t n m v e tau/\
 0<p.rawMargin q (42*q) (37*q) t n m v e tau
structure Valid : Prop where
 base:3000<=p.b
 depth:2<=p.s
 degree:4<=p.J
 room:2*(p.b+p.r)<=p.J+p.s
 refundEq:ubo.usd (p.b+p.r) p.s p.r p.J=6*p.refund
 seed:p.J+42*p.s+2*(p.b+p.r+p.u+p.x)+42<=p.T
 deficit:p.s*82300+2*p.x*285962<=p.D+1
 weightCap:∀ v e:ℕ,e+3*v<=285962->
  2*(p.b*1476740+p.u*v+p.x*e)+p.s*(5669630-1048574)<=p.W+1
 single:p.x=1
 tailL:p.L=2*(p.s+1)
 tailU:p.U=(p.s+1)*(p.J+p.s+1)
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n m v e tau:ℤ) (pass:p.Pass q t n m v e tau):
 0<p.rawMargin q H h t n m v e tau:=by
 obtain ⟨_,p0,p1,p2⟩:=pass
 have eq:37*(q:ℤ)*p.rawMargin q H h t n m v e tau=
  (42*(q:ℤ)-H)*p.rawMargin q (5*q) 0 t n m v e tau +
  ((H:ℤ)-5*q-h)*p.rawMargin q (42*q) 0 t n m v e tau +
  (h:ℤ)*p.rawMargin q (42*q) (37*q) t n m v e tau:=by
  unfold rawMargin sourcePart cofactorPart part groupedDebt localCost;push_cast;ring
 have qp:0<q:=by omega
 have a:0<=42*(q:ℤ)-H:=by omega
 have b:0<=(H:ℤ)-5*q-h:=by omega
 have c:0<=(h:ℤ):=by omega
 by_contra! bad
 have left:=mul_nonpos_of_nonneg_of_nonpos (by positivity:0<=37*(q:ℤ)) bad
 rcases (show 0<42*(q:ℤ)-H\/0<(H:ℤ)-5*q-h\/0<(h:ℤ) by omega) with z|z|z
 ·have:=mul_pos z p0;have:=mul_nonneg b p1.le;have:=mul_nonneg c p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_pos z p1;have:=mul_nonneg c p2.le;omega
 ·have:=mul_nonneg a p0.le;have:=mul_nonneg b p1.le;have:=mul_pos z p2;omega
theorem tailDebt (hp:p.Valid) (n T H:ℕ) (ht:H<=T):
 (Fintype.card (ExceptionalRows (Fin n) p.s (p.J+p.s) T H (fun _=>p.x)):ℤ)-
  Fintype.card (ExceptionalColumns (Fin n) p.s (p.J+p.s) T H (fun _=>p.x) (fun _=>2))<=
  n*(p.L*((T:ℤ)+1)+p.U*H):=by
 rw[hp.single,hp.tailL,hp.tailU]
 have single:
  (∑ i:Fin 1,(((testBox p.s (p.J+p.s) T H i.val).card:ℤ)-(auxBox p.s (p.J+p.s) T H 2 i.val).card))<=
   ((2*(p.s+1):ℕ):ℤ)*((T:ℤ)+1)+((p.s+1)*(p.J+p.s+1):ℕ)*H:=by
  rw[Fin.sum_univ_one]
  unfold testBox auxBox
  rw[card_box,card_box]
  simp only [Fin.val_zero,Nat.mul_zero,Nat.zero_mul,add_zero]
  have h2:2<=p.J+p.s:=by have:=hp.degree;omega
  push_cast [Nat.cast_sub ht,Nat.cast_sub h2]
  linarith only[show 0<=((p.s:ℤ)+1)*(2*(H:ℤ)) by positivity]
 have hr:(Fintype.card (ExceptionalRows (Fin n) p.s (p.J+p.s) T H (fun _=>1)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((testBox p.s (p.J+p.s) T H i.val).card:ℤ)):=by
  simp only[ExceptionalRows,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 have hc:(Fintype.card (ExceptionalColumns (Fin n) p.s (p.J+p.s) T H (fun _=>1) (fun _=>2)):ℤ)=
  (n:ℤ)*(∑ i:Fin 1,((auxBox p.s (p.J+p.s) T H 2 i.val).card:ℤ)):=by
  simp only[ExceptionalColumns,Fintype.card_sigma,Fintype.card_coe,Finset.sum_const,
   Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_sum,Nat.cast_id]
 rw[hr,hc,<- mul_sub,<- Finset.sum_sub_distrib]
 exact mul_le_mul_of_nonneg_left single (Nat.cast_nonneg n)
theorem regularCost (hp:p.Valid) (q T H:ℕ) (hc:q*(p.J+4*p.s)<=T+p.s*H+1):
 (Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)):ℤ)=
 (feeRows (p.b+p.r) p.s p.r p.J:ℤ)*((T:ℤ)+p.s*H+1)-p.refund*q:=by
 have ct:=ubo.uvV (p.b+p.r) p.s p.r p.J q (T+p.s*H) hp.room (by omega) hc
 rw[hp.refundEq] at ct
 generalize Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H))=nn at ct ⊢
 change 6*nn+q*(6*p.refund)=6*(feeRows (p.b+p.r) p.s p.r p.J*(T+p.s*H+1)) at ct
 zify at ct
 linarith only[ct]
theorem weightLarge (hp:p.Valid) (r t e:ℕ):
 5669630<=2*(p.b*1476740+p.r*r+p.u*t+p.x*e)-1:=by
 have:=hp.base
 omega
theorem weightEq (hp:p.Valid) (nr n m v e:ℕ) (part:n+m+v+nr+e=2097152):
 ((2*(p.b*1476740+p.r*nr+p.u*v+p.x*e)-1:ℕ):ℤ)=p.affineWeight n m v e:=by
 have h:=p.weightLarge hp nr v e
 have pos:1<=2*(p.b*1476740+p.r*nr+p.u*v+p.x*e):=by omega
 have hr:(nr:ℤ)=2097152-(n:ℤ)-m-v-e:=by omega
 unfold affineWeight
 push_cast [Nat.cast_sub pos];rw[hr]
theorem weightMax (hp:p.Valid) (w wf nr nt ne:ℕ) (hi:wf<=5669630) (ch:ne+3*nt<=285962)
 (wt:w+2*p.r*nr<=2*(p.b*1476740+p.r*nr+p.u*nt+p.x*ne)-1+p.s*(wf-1048574)):
 w<=p.W:=by
 have h:=p.weightLarge hp nr nt ne
 have hsub:1<=2*(p.b*1476740+p.r*nr+p.u*nt+p.x*ne):=by omega
 have upper:=Nat.mul_le_mul_left p.s (Nat.sub_le_sub_right hi 1048574)
 have wfmax:=hp.weightCap nt ne ch
 zify [hsub] at wt
 zify at wfmax upper ⊢
 linarith only[wt,wfmax,upper]
theorem seedBounds (hp:p.Valid) (q H h:ℕ) (ht:H<=42*q) (hh:h+5*q<=H):
 H<=p.T*q/\q*(p.J+p.s)+h*p.s<=p.T*q+1/\
 q*(p.J-4+(p.s-1))+h*(p.s-1)<=p.T*q-H+1/\
 q*(p.J+4*p.s)<=p.T*q+p.s*H+1/\
 q*(p.s+2*(p.b+p.r+p.u+p.x))<=p.T*q-H+1:=by
 have u:=Nat.mul_le_mul_right q hp.seed
 have t1:=Nat.mul_le_mul_right p.s (show h<=37*q by omega)
 have t2:=Nat.mul_le_mul_left h (Nat.sub_le p.s 1)
 have v:=Nat.mul_le_mul_left q (show p.J-4+(p.s-1)<=p.J+p.s by omega)
 have big:H<=p.T*q:=by linarith only[u,ht,Nat.zero_le (p.J*q),Nat.zero_le (p.s*q),Nat.zero_le ((p.b+p.r+p.u+p.x)*q)]
 have n1:=Nat.zero_le (p.s*q)
 have n2:=Nat.zero_le ((p.b+p.r+p.u+p.x)*q)
 have n3:=Nat.zero_le (p.J*q)
 have n4:=Nat.zero_le (p.s*H)
 refine ⟨big,?_,?_,?_,?_⟩
 ·linarith only[u,t1,n1,n2]
 ·zify [big];zify at u t1 t2 v ht n1 n2;linarith only[u,t1,t2,v,ht,n1,n2]
 ·linarith only[u,n1,n2,n4]
 ·zify [big];zify at u n1 n3 ht;linarith only[u,n1,n3,ht]
theorem sourceEq (hp:p.Valid) (W q h tau:ℕ):
 rectangleDimension 1048575 W p.s q (p.T*q) p.J tau h 1=p.sourcePart q h W tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by have:=hp.depth;omega)]
 unfold sourcePart part;push_cast;ring
theorem cofactorEq (hp:p.Valid) (W WF q H h tau:ℕ) (hW:WF<=W) (hT:H<=p.T*q):
 rectangleDimension 1048575 (W-WF) (p.s-1) q (p.T*q-H) (p.J-4) tau h 2=p.cofactorPart q H h W WF tau:=by
 rw[ufm _ _ _ _ _ _ _ _ _ (by decide) (by have:=hp.depth;omega),Nat.cast_sub hW,Nat.cast_sub hT]
 unfold cofactorPart part;push_cast;ring
private theorem charge_gap (wf:ℕ) (k:I->ℕ) (Az:Finset I):
 (wf:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (k i)=G_val wf k Az:=by
 classical
 have hsum:(∑ i∈Az,ucU.charge (k i))=
  (((Az.filter fun i=>k i=1).card+3*(Az.filter fun i=>k i=2).card +
   5*(Az.filter fun i=>3<=k i).card:ℕ):ℤ) -
  ((Az.filter fun i=>k i=0).card:ℤ):=by
  have term (i:I):ucU.charge (k i)=(if k i=1 then (1:ℤ) else 0) +
   (if k i=2 then 3 else 0)+(if 3<=k i then 5 else 0) -
   (if k i=0 then 1 else 0):=by
   unfold ucU.charge;split_ifs<;>omega
  simp only[term,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite,
   Finset.sum_const_zero,add_zero,sub_zero,Finset.sum_const,nsmul_eq_mul]
  push_cast;ring
 unfold G_val
 rw[hsum]
 ring
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Finset.univ.filter fun i:I=>f.k i=2/\exceptional f i
private theorem ue9 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=(uc1.exceptions f).card:=rfl
private theorem ud4 {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):
 (excTwo f).card=exceptionalCount f:=by
 classical
 let B:=Finset.univ.filter (fun i:I=>f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (exceptional f)
 have s:B.filter (fun i=> ¬exceptional f i)=regular f:=by unfold B regular;rw[Finset.filter_filter]
 have e:B.filter (exceptional f)=excTwo f:=by unfold B excTwo;rw[Finset.filter_filter]
 rw[s,e] at eq
 have hec:exceptionalCount f=B.card-(regular f).card:=rfl
 omega
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 2*(p.b*A+p.r*(regular f).card+p.u*(three f).card+p.x*(excTwo f).card)-1
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 p.b+(if i∈regular f then p.r else 0)+(if i∈three f then p.u else 0)+(if i∈excTwo f then p.x else 0)
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 (if i∈regular f then p.r else 0)+(if i∈excTwo f then p.x else 0)
private theorem ugs (hp:p.Valid) {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (Az:Finset I) (many:A<=Az.card) (forced:three f ⊆ Az):
 p.weight f < ∑ i:I,if i∈Az then 2*p.primaryDepth f i else 2*p.missDepth f i:=by
 classical
 have split (i:I):
  (if i∈Az then 2*p.primaryDepth f i else 2*p.missDepth f i)=
   (if i∈Az then 2*p.b else 0) +
   (if i∈regular f then 2*p.r else 0) +
   (if i∈three f then 2*p.u else 0) +
   (if i∈excTwo f then 2*p.x else 0):=by
  by_cases hA:i∈Az
  ·by_cases hR:i∈regular f<;>by_cases hT:i∈three f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,hT,hE,ite_true,ite_false,primaryDepth]<;>ring
  ·have nt:i ∉ three f:=fun ht=>hA (forced ht)
   by_cases hR:i∈regular f<;>by_cases hE:i∈excTwo f <;>
    simp only[hA,hR,nt,hE,ite_true,ite_false,missDepth]<;>ring
 have hsum (S:Finset I) (c:ℕ):(∑ i:I,if i∈S then c else 0)=S.card*c:=by
  rw[Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const,smul_eq_mul]
 simp only[split,Finset.sum_add_distrib,hsum]
 unfold weight
 have hA:A=1476740:=rfl
 rw[hA] at many ⊢
 have pos:0<2*(p.b*1476740+p.r*(regular f).card+p.u*(three f).card+p.x*(excTwo f).card):=by
  have:=hp.base;omega
 apply lt_of_lt_of_le (Nat.sub_lt pos (by decide:0<1))
 linarith only[Nat.mul_le_mul_left p.b many]
private theorem order_at (k r t e l:ℕ) (hk:k<=3)
 (eq:resultantOrder (p.b+r+t+e) k p.s<=l+2*r):
 (2*p.b:ℤ)+2*(t:ℤ)+2*(e:ℤ)+p.s*(2*(k:ℤ)-1)<=(l:ℤ):=by
 interval_cases k<;>simp[resultantOrder] at eq ⊢<;>omega
private theorem ufv (hp:p.Valid) {u₀ u₁:I->K} {q:ℕ} {f:Model u₀ u₁ q} {Q:BiPoly (Polynomial K)}
 {Az:Finset I} (kcap: ∀ i,f.k i<=3) (forced:three f ⊆ Az) (hexc:(excTwo f).card<=285962)
 (wt:ubm Q wY+2*p.r*(regular f).card<=p.weight f+p.s*(f.WF-(wY-1)))
 (ordQ: ∀ i,resultantOrder (p.primaryDepth f i) (f.k i) p.s<=lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)+(if i∈regular f then 2*p.r else 0))
 (gapHi:G_val f.WF f.k Az<82301):
 (ubm Q wY:ℤ) -
  (∑ i∈Az,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
  2*(p.b:ℤ)*((Az.card:ℤ)-(A:ℤ))<=p.D:=by
 classical
 have site (i:I):
  (2*p.b:ℤ)+(if i∈three f then (2*p.u:ℤ) else 0)+(if i∈excTwo f then (2*p.x:ℤ) else 0)+p.s*(2*(f.k i:ℤ)-1)<=
   lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):=by
  have h:=p.order_at (f.k i) (if i∈regular f then p.r else 0) (if i∈three f then p.u else 0)
   (if i∈excTwo f then p.x else 0)
   (lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i)) (kcap i)
   (by simpa only [primaryDepth,mul_ite,mul_zero] using ordQ i)
  push_cast at h;norm_num[mul_ite,mul_zero] at h ⊢;exact h
 have sumL:=Finset.sum_le_sum (s:=Az) (fun i _=>site i)
 rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,<- Finset.sum_filter,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr forced,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,<- Finset.mul_sum] at sumL
 simp only[nsmul_eq_mul] at sumL
 have cg:G_val f.WF f.k Az=(f.WF:ℤ)-(wY-1:ℕ) - ∑ i∈Az,ucU.charge (f.k i):=
  (charge_gap f.WF f.k Az).symm
 have chEq:(∑ i∈Az,ucU.charge (f.k i))=∑ i∈Az,(2*(f.k i:ℤ)-1):=by
  apply Finset.sum_congr rfl;intro i _;unfold ucU.charge;rw[min_eq_left (kcap i)]
 rw[chEq] at cg
 have hw:(wY-1:ℕ)=1048574:=by decide
 rw[hw] at cg
 have hpos:1<=2*(p.b*1476740+p.r*(regular f).card+p.u*(three f).card+p.x*(excTwo f).card):=by
  have:=hp.base;omega
 have wI:=Int.ofNat_le.mpr wt
 have hwf:=f.lower
 unfold weight at wI
 rw[hw,show A=1476740 from rfl] at wI
 rw[hw] at hwf
 push_cast [Nat.cast_sub hwf,Nat.cast_sub hpos] at wI
 have hG:(f.WF:ℤ)-1048574-(∑ i∈Az,(2*(f.k i:ℤ)-1))<=82300:=by omega
 have hEC:((excTwo f).card:ℤ)<=285962:=by exact_mod_cast hexc
 have g:=mul_le_mul_of_nonneg_left hG (Int.natCast_nonneg p.s)
 have e:=mul_le_mul_of_nonneg_left hEC (Int.natCast_nonneg p.x)
 have fit:=mul_nonneg (Int.natCast_nonneg p.x) (Int.natCast_nonneg (Az ∩ excTwo f).card)
 have hd:=hp.deficit
 zify at hd
 rw[show A=1476740 from rfl]
 push_cast at sumL ⊢
 linarith only[wI,sumL,g,e,fit,hd]
private theorem ugm {u₀ u₁:I->K} {q:ℕ}
 (f:Model u₀ u₁ q) (T H:ℕ) (kcap: ∀ i,f.k i<=3):
 (∑ i:I,p.localCost q T H (p.primaryDepth f i) (f.k i))=
  (count f.k 0:ℤ)*p.localCost q T H p.b 0 +
  (count f.k 1:ℤ)*p.localCost q T H p.b 1 +
  (exceptionalCount f:ℤ)*p.localCost q T H (p.b+p.x) 2 +
  ((regular f).card:ℤ)*p.localCost q T H (p.b+p.r) 2 +
  (count f.k 3:ℤ)*p.localCost q T H (p.b+p.u) 3:=by
 classical
 let s0:=Finset.univ.filter fun i:I=>f.k i=0
 let s1:=Finset.univ.filter fun i:I=>f.k i=1
 let s2e:=excTwo f
 let s2r:=regular f
 let s3:=Finset.univ.filter fun i:I=>f.k i=3
 have hpart: ∀ i:I,
  p.localCost q T H (p.primaryDepth f i) (f.k i)=
  (if i∈s0 then p.localCost q T H p.b 0 else 0) +
  (if i∈s1 then p.localCost q T H p.b 1 else 0) +
  (if i∈s2e then p.localCost q T H (p.b+p.x) 2 else 0) +
  (if i∈s2r then p.localCost q T H (p.b+p.r) 2 else 0) +
  (if i∈s3 then p.localCost q T H (p.b+p.u) 3 else 0):=by
  intro i;have hk:=kcap i
  have notreg (h:f.k i≠2):i ∉ regular f:=fun hr=>h (Finset.mem_filter.mp hr).2.1
  have notexc (h:f.k i≠2):i ∉ excTwo f:=fun he=>h (Finset.mem_filter.mp he).2.1
  have notthree (h:f.k i≠3):i ∉ three f:=fun ht=>h (Finset.mem_filter.mp ht).2
  interval_cases hki:f.k i
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide);have nt:=notthree (by decide)
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,nt,primaryDepth]
  ·have nt:=notthree (by decide)
   by_cases hex:exceptional f i
   ·have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 hex
    have he:i∈excTwo f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    simp[s0,s1,s2e,s2r,s3,hki,nr,he,nt,primaryDepth]
   ·have hr:i∈regular f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki,hex⟩
    have he:i ∉ excTwo f:=fun h=>hex (Finset.mem_filter.mp h).2.2
    simp[s0,s1,s2e,s2r,s3,hki,hr,he,nt,primaryDepth]
  ·have nr:=notreg (by decide);have ne:=notexc (by decide)
   have ht:i∈three f:=Finset.mem_filter.mpr ⟨Finset.mem_univ i,hki⟩
   simp[s0,s1,s2e,s2r,s3,hki,nr,ne,ht,primaryDepth]
 simp only[hpart,Finset.sum_add_distrib,<- Finset.sum_filter,
  Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul]
 dsimp only[s0,s1,s2e,s2r,s3]
 rw[ud4];rfl
private theorem ugg {α:Type*} (s:Finset α) (f g:α->ℕ):
 (∑ i∈s,((f i:ℤ)-(g i:ℤ)))=((∑ i∈s,f i:ℕ):ℤ)-((∑ i∈s,g i:ℕ):ℤ):=by
 rw[Finset.sum_sub_distrib,Nat.cast_sum,Nat.cast_sum]
private theorem uex (S:Finset I):
 ∃ r:Fin S.card->I,(∀ j,r j∈S)/\(∀ i∈S,∃ j,r j=i):=by
 classical
 let e:Fin S.card ≃ ↥S:=(Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
 refine ⟨fun r=>(e r).val,fun r=>(e r).property,?_⟩
 intro i hi;exact ⟨e.symm ⟨i,hi⟩,congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)⟩
private theorem ueH {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈regular f):f.k i=2/\
 evalXAt (f.F.coeff 1) (BinaryIRSProfile.domain i)≠0/\p.primaryDepth f i=(p.b+p.r)/\p.missDepth f i=p.r:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nt:i ∉ three f:=fun ht=>(by decide:(2:ℕ)≠3) (fibre.1.symm.trans (Finset.mem_filter.mp ht).2)
 have ne:i ∉ excTwo f:=fun he=>fibre.2 (Finset.mem_filter.mp he).2.2
 refine ⟨fibre.1,fibre.2,?_,?_⟩
 ·simp[primaryDepth,h,nt,ne]
 ·simp[missDepth,h,ne]
private theorem exc_site {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (i:I) (h:i∈excTwo f):f.k i=2/\exceptional f i/\p.missDepth f i=p.x:=by
 have fibre:=(Finset.mem_filter.mp h).2
 have nr:i ∉ regular f:=fun hr=>(Finset.mem_filter.mp hr).2.2 fibre.2
 exact ⟨fibre.1,fibre.2,by simp[missDepth,nr,h]⟩
private theorem exc_tail {u₀ u₁:I->K} {q H:ℕ} (f:Model u₀ u₁ q)
 (height:mixed q f.F<=H) (i:I) (hi:i∈excTwo f):
 ∃ L:Fibre K,L≠0/\Bounds L 0 2 H/\
  (localized (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i) f.fc).coeff 0=(Polynomial.X:Fibre K)^(2+1)*L:=by
 obtain ⟨k,ex⟩:=(Finset.mem_filter.mp hi).2
 obtain ⟨L,n,b,e⟩:=ukE f height i ex
 rw[k] at b e;exact ⟨L,n,b,e⟩
private theorem depth_le {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):
 p.primaryDepth f i<=p.b+p.r+p.u+p.x:=by
 unfold primaryDepth;split_ifs<;>omega
private theorem ugn {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (kcap: ∀ i,f.k i<=3):
 count f.k 0+count f.k 1+count f.k 3+(regular f).card+exceptionalCount f=2097152/\
 (three f).card=count f.k 3:=by
 classical
 have sumk:=ucg.sum_by_k (Finset.univ:Finset I) f.k kcap (fun _=>1)
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,BinaryLargeGap.index_card,mul_one] at sumk
 change 2097152=count f.k 0+count f.k 1+count f.k 2+count f.k 3 at sumk
 have regs:(regular f).card<=count f.k 2:=by
  unfold regular count;apply Finset.card_le_card;intro i hi'
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,(Finset.mem_filter.mp hi').2.1⟩
 have h3:(three f).card=count f.k 3:=by unfold three count;congr 1
 refine ⟨?_,h3⟩
 have hec:exceptionalCount f=count f.k 2-(regular f).card:=rfl
 exact (fun a b c d r e (h1:2097152=a+b+c+d) (h2:r<=c) (h3:e=c-r)=>
  (by omega:a+b+d+r+e=2097152)) _ _ _ _ _ _ sumk regs hec
private theorem three_mem {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) {i:I} (hi:i∈three f):
 f.k i=3:=(Finset.mem_filter.mp hi).2
attribute [local irreducible] excTwo regular three count exceptionalCount
private theorem nr_eq_aux {a b d r e:ℕ} (h:a+b+d+r+e=2097152):
 (r:ℤ)=2097152-(a:ℤ)-(b:ℤ)-(d:ℤ)-(e:ℤ):=by omega
private theorem ugk {W₁ W₂:ℕ} (h:W₁=W₂) (w s q T J d h₀:ℕ):
 Fintype.card (GradedSlots w W₁ s q T J d h₀)=
 Fintype.card (GradedSlots w W₂ s q T J d h₀):=by cases h;rfl
private theorem ugx {n b:ℕ} (a:Fin n->ℕ) (s v J q T:ℕ)
 (same: ∀j,a j=b):
 (∑j,Fintype.card (ubo.TightTests (a j) s v J q T))=
 n*Fintype.card (ubo.TightTests b s v J q T):=by
 simp only[same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_fin]
theorem pay (hp:p.Valid) (witness:ℕ->CapWitness) {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (price:uhe.allowance p.b (p.J+4*p.s) p.W p.D q ((p.T+p.s*42)*q) (p.cap*q) (witness q)=true)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:p.Pass q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (p.cap*q+2097152*(42*q)):=by
 classical
 let H:=mixed q f.F
 let h:=seedDegree d
 let T:=p.T*q
 have height:H<=42*q:=window.height
 have hseed:h+5*q<=H:=
  (ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).2.2
 have hlo:5*q<=H:=Nat.le_trans (Nat.le_add_left _ _) hseed
 have hexc:(excTwo f).card<=285962:=by
  have hc:=window.charge
  unfold uc1.charge at hc
  rw[ue9]
  exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hc)
 obtain ⟨part,h3⟩:=ugn f kcap
 obtain ⟨hT,sr,cr,hc,localBound⟩:=p.seedBounds hp q H h height hseed
 change H<=T at hT
 have hW_eq:(p.weight f:ℤ)=p.affineWeight (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f):=by
  unfold weight
  rw[show A=1476740 from rfl,h3,ud4];exact p.weightEq hp (regular f).card _ _ _ _ part
 have roomS:1048575*(p.J+p.s)+p.s*d.natDegree<=p.weight f:=by
  have hw:=pass.1.1;rw[<- hW_eq] at hw
  exact_mod_cast hw
 have hWF_le:f.WF<=p.weight f:=by
  unfold weight;rw[show A=1476740 from rfl]
  exact hi.trans (p.weightLarge hp _ _ _)
 have roomC:1048575*(p.J-4+(p.s-1))+(p.s-1)*d.natDegree<=p.weight f-f.WF:=by
  have hw:=pass.1.2;rw[<- hW_eq] at hw
  apply Int.ofNat_le.mp;push_cast [Nat.cast_sub hWF_le]
  linarith only[hw]
 have lowG:rectangleDimension 1048575 (p.weight f) p.s q T p.J d.natDegree h 1<=
  2*(Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h):ℤ):=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (p.weight f) p.s q T p.J d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomS) sr).1
 have highG:2*(Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h):ℤ)<=
  rectangleDimension 1048575 (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h 2:=by
  rw[uf2 _ _ _ _ _ _ _ _ (by decide:1<wY)]
  exact (ufl 1048575 (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h (by decide)
   (by simpa only [Nat.mul_comm d.natDegree] using roomC) cr).2
 have se:=p.sourceEq hp (p.weight f) q h d.natDegree
 have ce:=p.cofactorEq hp (p.weight f) f.WF q H h d.natDegree hWF_le hT
 have pos:=p.ugr q H h hq hlo height hseed _ _ _ _ _ _ pass
 have hnr:((regular f).card:ℤ)=2097152-(count f.k 0:ℤ)-(count f.k 1:ℤ)-(count f.k 3:ℤ)-(exceptionalCount f:ℤ):=
  nr_eq_aux part
 have local_eq (i:I):p.localCost q T H (p.primaryDepth f i) (f.k i)=
  (Fintype.card (Seeds (p.primaryDepth f i) p.s q T):ℤ) -
   Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H)):=by
  have hd:=p.depth_le f i
  have r1:q*(p.s+2*p.primaryDepth f i)<=T+1:=by
   have le:=Nat.mul_le_mul_left q (show p.s+2*p.primaryDepth f i<=p.s+2*(p.b+p.r+p.u+p.x) by omega)
   exact le.trans (localBound.trans (Nat.add_le_add_right (Nat.sub_le _ _) 1))
  have r2:q*(p.s-1+2*(p.primaryDepth f i-f.k i))<=T-H+1:=
   (Nat.mul_le_mul_left q (by omega:p.s-1+2*(p.primaryDepth f i-f.k i)<=p.s+2*(p.b+p.r+p.u+p.x))).trans localBound
  have a:=udb (p.primaryDepth f i) p.s q T r1
  have b:=udb (p.primaryDepth f i-f.k i) (p.s-1) q (T-H) r2
  unfold localCost;zify [hT] at a b;linarith only[a,b]
 have budget:rectangleDimension 1048575 (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h 2 +
  2*((∑ i,p.localCost q T H (p.primaryDepth f i) (f.k i)) +
   ((regular f).card:ℤ)*((feeRows (p.b+p.r) p.s p.r p.J:ℤ)*((T:ℤ)+p.s*H+1)-p.refund*q) +
   (exceptionalCount f:ℤ)*(p.L*((T:ℤ)+1)+p.U*H)) <
  rectangleDimension 1048575 (p.weight f) p.s q T p.J d.natDegree h 1:=by
  rw[se,ce,p.ugm f T H kcap]
  unfold rawMargin groupedDebt at pos;rw[<- hW_eq,<- hnr] at pos
  have hwf_sub:((f.WF:ℤ)-5242874)+5242874=(f.WF:ℤ):=by ring
  rw[hwf_sub] at pos;dsimp only[T] at pos ⊢;linarith only[pos]
 simp only[local_eq] at budget;rw[ugg] at budget
 have rr:=p.regularCost hp q T H hc
 have td:=(p.tailDebt hp (excTwo f).card T H hT).trans_eq (by rw[ud4])
 have num_surp:
  (∑ i,Fintype.card (Seeds (p.primaryDepth f i) p.s q T)) +
   (regular f).card*Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x)) +
   Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x) (fun _=>2)):=by
  apply Int.ofNat_lt.mp;push_cast;rw[rr];push_cast at budget td ⊢;linarith only[lowG,highG,budget,td]
 obtain ⟨r,rmem,ronto⟩:=uex (regular f)
 obtain ⟨e,emem,eonto⟩:=uex (excTwo f)
 choose L Ln Lb Lf using fun i=>exc_tail f le_rfl (e i) (emem i)
 have facts (j:Fin (regular f).card):=p.ueH f (r j) (rmem j)
 have num_full:
  (∑ i,Fintype.card (Seeds (p.primaryDepth f i) p.s q T)) +
   (∑ j,Fintype.card (ubo.TightTests (p.primaryDepth f (r j)) p.s p.r p.J q (T+p.s*H))) +
   Fintype.card (ExceptionalRows (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x)) +
   Fintype.card (GradedSlots wY (p.weight f-wdeg wY f.F) (p.s-1) q (T-mixed q f.F) (p.J-4) d.natDegree h) <
  Fintype.card (GradedSlots wY (p.weight f) p.s q T p.J d.natDegree h) +
   (∑ i,Fintype.card (Seeds (p.primaryDepth f i-f.k i) (p.s-1) q (T-H))) +
   Fintype.card (ExceptionalColumns (Fin (excTwo f).card) p.s (p.J+p.s) T H (fun _=>p.x) (fun _=>2)):=by
  have tc:(∑ j,Fintype.card (ubo.TightTests (p.primaryDepth f (r j)) p.s p.r p.J q (T+p.s*H)))=
   (regular f).card*Fintype.card (ubo.TightTests (p.b+p.r) p.s p.r p.J q (T+p.s*H)):=by
   exact ugx (fun j=>p.primaryDepth f (r j)) _ _ _ _ _ (fun j=>(facts j).2.2.1)
  have gc:Fintype.card (GradedSlots wY (p.weight f-wdeg wY f.F) (p.s-1) q (T-mixed q f.F) (p.J-4) d.natDegree h)=
   Fintype.card (GradedSlots wY (p.weight f-f.WF) (p.s-1) q (T-H) (p.J-4) d.natDegree h):=
   ugk (congrArg (p.weight f - ·) f.fw) _ _ _ _ _ _ _
  rw[tc,gc];exact num_surp
 have cover (i:I) (hi':i∈regular f): ∃ j,r j=i/\(p.r:ℕ)=p.r:=by
  obtain ⟨j,hj⟩:=ronto i hi';exact ⟨j,hj,rfl⟩
 have mark (i:I) (non:p.missDepth f i≠0):
  (∃ j,r j=i/\p.r=p.missDepth f i)\/(∃ j,e j=i/\p.x=p.missDepth f i):=by
  by_cases hr:i∈regular f
  ·obtain ⟨j,hj⟩:=ronto i hr;exact Or.inl ⟨j,hj,(p.ueH f i hr).2.2.2.symm⟩
  by_cases he:i∈excTwo f
  ·obtain ⟨j,hj⟩:=eonto i he;exact Or.inr ⟨j,hj,(p.exc_site f i he).2.2.symm⟩
  ·simp[missDepth,hr,he] at non
 have cd:=(ue6 f.F q wY f.slope f.invariant (f.degree 0) f.quartic d red).1
 have hs:1<=p.s:=by have:=hp.depth;omega
 obtain ⟨u,v,nz,capG,primary,rtests,etests⟩:=uda.tightCompanion47
  (W:=p.weight f) (J:=p.J) (JB:=p.J+p.s) (q:=q) (T:=T) (H:=H)
  (by decide:1<wY) hs hT (Or.inr le_rfl) BinaryIRSProfile.domain (linePow u₀ u₁ q) (ubx.ugF u₀ u₁ q)
  f.k (p.primaryDepth f) r e (fun _=>p.r) (fun j=>p.primaryDepth f (r j)) (fun _=>p.x)
  f.fc f.F f.eq le_rfl f.irreducible f.slope f.invariant f.lifted d red.1 red.2.1 cd
  f.degree f.ord f.exactOrd (fun _=>(Polynomial.X:Fibre K)^3) L (fun _=>2)
  (fun _=>by have:=hp.degree;omega) Ln (fun _=>uda.uCIY 3 (by decide)) Lb num_full
 have gs:=(uck.unI (by decide:0<wY) u).2.1
 have bound:(Polynomial.resultant f.F (uck.source q T u) 1 p.s).natDegree<=p.J+4*p.s:=
  udR.uAGo (R:=K[X][X]) (F:=FractionRing K[X][X])
   (shearRatio d) f.F (uck.source q T u) p.s p.J f.slope gs cd.le capG
 obtain ⟨Q,E,proper,qcap,ec,sc,wt,ordQ,capQ⟩:=uda.urR
  (by decide:1<wY) hs BinaryIRSProfile.domain (linePow u₀ u₁ q) r e (regular f) p.r
  f.k (p.primaryDepth f) (p.missDepth f) (fun _=>p.r) (fun _=>p.x) (fun _=>3) cover mark
  f.fc f.F f.eq (le_rfl:mixed q f.F<=H) f.irreducible f.slope f.invariant f.fw.le f.lower
  f.quartic f.ord (fun j=>(facts j).1) (fun j=>(facts j).2.1)
  u v nz bound primary rtests L Lf etests
 have rcard:(regular f).card<=2097152:=by
  have:=Finset.card_le_univ (regular f);rw[BinaryLargeGap.index_card] at this;exact this
 rw[Fintype.card_fin] at ec
 have exc:E.card<=2097152*(42*q):=ec.trans (Nat.mul_le_mul rcard height)
 have upper: ∀ j a,((Q.coeff j).coeff a).natDegree<=(p.T+p.s*42)*q:=by
  intro j a
  apply (sc j a).trans
  dsimp only[T]
  linarith only[Nat.mul_le_mul_left p.s height]
 have hcharge:(excTwo f).card+3*(three f).card<=285962:=by
  rw[ue9,h3]
  have he:count f.k 3=(uc1.forced f).card:=by unfold count uc1.forced;rfl
  rw[he]
  have ch:=window.charge
  unfold uc1.charge at ch
  omega
 have qw:ubm Q wY<=p.W:=by
  unfold weight at wt
  rw[show A=1476740 from rfl,show wY-1=1048574 by decide] at wt
  exact p.weightMax hp _ _ _ _ _ hi hcharge wt
 have forced (z:K) (hz:z∈S):three f ⊆ Az z:=by
  obtain ⟨dz⟩:=native z hz;intro i hi';rw[<- dz.fitSet];apply dz.forcedFits i;rw[dz.orders];exact three_mem f hi'
 have roots: ∀ z∈S \ E,BCHKSSubstitutionVanish.triEval Q z (P z)=0:=by
  intro z hz;have hzS:=(Finset.mem_sdiff.mp hz).1;obtain ⟨dz⟩:=native z hzS
  have pd:(P z).natDegree<=wY:=dz.message ▸ dz.D.hPdeg
  have root:evalContact (ubu f.F z) (P z)=0:=by
   rw[<- dz.message,<- dz.contact];unfold ubY.ubN.F;exact dz.D.hFvan
  have fit (i:I):i∈Az z↔(P z).eval (BinaryIRSProfile.domain i)=(linePow u₀ u₁ q i).eval z:=by
   rw[ubx.udz,<- dz.fitSet,dz.fullFits,dz.message,dz.received]
  have many:A<=(Az z).card:=dz.fitSet ▸ dz.D.hAz_card
  exact capQ z (Finset.mem_sdiff.mp hz).2 (P z) (Az z) pd root fit
   (p.ugs hp f (Az z) many (forced z hzS))
 have deficit (z:K) (hz:z∈S \ E):
  (ubm Q wY:ℤ) -
   (∑ i∈Az z,(lineOrd Q (BinaryIRSProfile.domain i) (linePow u₀ u₁ q i):ℤ)) +
   2*(p.b:ℤ)*((Az z).card-(A:ℤ))<=p.D:=by
  have hzS:=(Finset.mem_sdiff.mp hz).1
  exact p.ufv hp kcap (forced z hzS) hexc wt ordQ (gap z hzS)
 let cost:=p.cap*q
 have ticket:SliceTicket u₀ u₁ q (S \ E) P Az cost:=
  SliceTicket.lineOrder Q p.b (p.J+4*p.s) ((p.T+p.s*42)*q) p.W p.D
   (witness q) price proper qcap upper qw roots deficit
 refine ⟨E,1,fun _=>S \ E,fun _=>cost,fun _=>Finset.sdiff_subset,?_,fun _=>ticket,?_⟩
 ·intro z hz
  by_cases zz:z∈E
  ·exact Finset.mem_union_left _ zz
  ·exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,Finset.mem_sdiff.mpr ⟨hz,zz⟩⟩)
 ·rw[Fin.sum_univ_one,Nat.add_comm];exact Nat.add_le_add_left exc cost
end Plan
end CrossPayment47
namespace uAYU
open CrossPayment47
private theorem src770:affineMoments 1048575 3138 24672 3139=![4928230,10309857160,0,0x26683b5eba18b4,0x16120d7de3388a0fb,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem src771:affineMoments 1048575 3138 24672 24673=![72512689,950105557168,0,0xdd36a4d71914850,0x37cae9f10aaf0fdc200,0,0,0]:=by
 apply udB 1048575 3138 24672 3139 10767 0 3138 0 3139 0 0 (by decide) _ _ src770
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufc:affineMoments 1048575 3138 24672 27811=![77436211,1076731158771,5152466819,0xfab21c3145a47aa,0x435f3d56aee03a81206,0x7af85711aa788ce46,135207171761189,8085510402821]:=by
 apply udB 1048575 3138 24672 24673 1569 1 3137 2 3137 2 (-2) (by decide) _ _ src771
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof770:affineMoments 1048575 3137 24668 3138=![4925091,10300006978,0,0x265ed68b3b8c9d,0x160adb1f5be576f0d,0,0,0]:=
 uel _ _ _ _ (by decide) (by decide) (by decide) _ (by decide +kernel)
private theorem cof771:affineMoments 1048575 3137 24668 24668=![72475466,949419100798,0,0xdd0dba5bcda2bd4,0x37bdafc12e5b24cfd94,0,0,0]:=by
 apply udB 1048575 3137 24668 3138 10765 0 3137 0 3138 0 0 (by decide) _ _ cof770
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
private theorem cof772:affineMoments 1048575 3137 24668 24669=![72478603,949496484314,0,0xdd125722db25658,0x37bf6c342af4fedc504,0,0,0]:=by
 rw[show (24669:ℕ)=24668+1 by decide,momentsNext,cof771]
 decide +kernel
private theorem cof773:affineMoments 1048575 3137 24668 27805=![77398987,1076020056986,5147540160,0xfa87b9a6ef66718,0x4350dc2d6b757fc5b54,0x7ad4d85170d509150,135054721218816,8075200551936]:=by
 apply udB 1048575 3137 24668 24669 1568 1 3137 2 3135 2 (-2) (by decide) _ _ cof772
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·intro j hj;constructor<;>simp only[diagonalWidth,diagonalTop,cut]<;>(try split_ifs)<;>omega
 ·decide +kernel
theorem ufa:affineMoments 1048575 3137 24668 27806=![77398988,1076020084791,5147543297,0xfa87ba138c5ee3a,0x4350dc5b804a944932e,0x7ad4dd846055778f2,135054808443101,8075210392705]:=by
 rw[show (27806:ℕ)=27805+1 by decide,momentsNext,cof773]
 decide +kernel
theorem uA6u:rankKerD 8465 3138=188378737739/\localMoment 8465 3138=1273225790056131:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6t:rankKerD 8465 3137=188328714266/\localMoment 8465 3137=1272816238453985:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6s:rankKerD 8464 3137=188280518344/\localMoment 8464 3137=1272366643838032:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA6v:rankKerD 8466 3138=188426953730/\localMoment 8466 3138=1273675634240352:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7n:rankKerD 9749 3138=255458347205/\localMoment 9749 3138=1942787716560535:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA7m:rankKerD 9747 3137=255276465095/\localMoment 9747 3137=1940972269929531:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA77:rankKerD 10758 3138=315432567608/\localMoment 10758 3138=2609197131960640:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
theorem uA76:rankKerD 10755 3137=315157924271/\localMoment 10755 3137=2606183794409355:=
 ubt.ubs _ _ _ _ (by decide +kernel) (by decide +kernel)
def priceWitness (q:ℕ):CapWitness:=
 ⟨true,989,12171950100,210,137,428028,10164245630,(if q=1 then 22334098578 else 39587199094),0,0⟩
theorem priced (q:ℕ) (hq:q=1\/q=2):
 uhe.allowance 8465 37224 39939219451 258829323 q (584271536*q)
  (5939999900000000000*q) (priceWitness q)=true:=by
 rcases hq with rfl|rfl<;>decide +kernel
def plan:Plan:=⟨8465,3138,1284,2293,1,24672,584139740,39939219451,258829323,5939999900000000000,399182654926,6278,87298729⟩
theorem valid:plan.Valid:=by
 constructor
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·decide
 ·intro v e h;dsimp only [plan];omega
 ·decide
 ·decide
 ·decide
def udx (q:ℕ) (t n₀ n₁ n₃ E tau:ℤ):Prop:=
 plan.Pass q t n₀ n₁ n₃ E tau
attribute [local irreducible] rankKerD localMoment in
theorem cross_pass (q:ℕ) (hq:q=1\/q=2) (t n₀ n₁ n₃ E tau:ℤ)
 (hn0:0<=n₀) (hn1:0<=n₁) (hv:0<=n₃) (he:0<=E) (hz:0<=tau)
 (plane:t+2*(n₀+n₁)<=529398) (ec:E+3*n₃<=285962)
 (tight42:1000*t+1317*(n₀+n₁)<=322017000+1145*n₃) (upper:t<=426756) (ht:tau<=t)
 (saved:1000000*t+2434298*n₀+1217079*n₁-1122903*n₃-74742*tau+31034*E<295248000000)
 (row:300917457693<=1000000*t+2490636*n₀+1245221*n₁-1108016*n₃-63613*tau):
 udx q t n₀ n₁ n₃ E tau:=by
 refine ⟨?_,?_,?_,?_⟩
 ·unfold Plan.Width Plan.affineWeight
  dsimp only[plan]
  constructor <;> norm_num <;> linarith only[hn1,ec,ht,tight42,saved,row]
 all_goals
  rcases hq with rfl|rfl <;>
   norm_num[Plan.rawMargin,Plan.affineWeight,Plan.sourcePart,Plan.cofactorPart,
    Plan.part,Plan.groupedDebt,Plan.localCost,plan,feeRows,ufc,ufa,
    uA6u.1,uA6u.2,uA6t.1,uA6t.2,uA6s.1,uA6s.2,uA6v.1,uA6v.2,uA7n.1,uA7n.2,uA7m.1,uA7m.2,uA77.1,uA77.2,uA76.1,uA76.2] <;>
   linarith only[hn1,hv,he,hz,ec,ht,saved,row]
noncomputable def excTwo {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):Finset I:=
 Plan.excTwo f
noncomputable def weight {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q):ℕ:=
 plan.weight f
noncomputable def primaryDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 plan.primaryDepth f i
noncomputable def missDepth {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q) (i:I):ℕ:=
 plan.missDepth f i
noncomputable def affineWeight (n₀ n₁ n₃ E:ℤ):ℤ:=
 plan.affineWeight n₀ n₁ n₃ E
def localCost (q T H m k:ℕ):ℤ:=
 plan.localCost q T H m k
def sourcePart (q h:ℕ) (W tau:ℤ):ℤ:=
 plan.sourcePart q h W tau
def cofactorPart (q H h:ℕ) (W WF tau:ℤ):ℤ:=
 plan.cofactorPart q H h W WF tau
def groupedDebt (q H:ℕ) (n₀ n₁ n₃ nᵣ nₑ:ℤ):ℤ:=
 plan.groupedDebt q H n₀ n₁ n₃ nᵣ nₑ
def rawMargin (q H h:ℕ) (t n₀ n₁ n₃ E tau:ℤ):ℤ:=
 plan.rawMargin q H h t n₀ n₁ n₃ E tau
theorem ugr (q H h:ℕ) (hq:q=1\/q=2)
 (hlo:5*q<=H) (hhi:H<=42*q) (hseed:h+5*q<=H)
 (t n₀ n₁ n₃ E tau:ℤ) (pass:udx q t n₀ n₁ n₃ E tau):
 0 < rawMargin q H h t n₀ n₁ n₃ E tau:=by
 exact plan.ugr q H h hq hlo hhi hseed t n₀ n₁ n₃ E tau pass
theorem ugZ {u₀ u₁:I->K} {q:ℕ} (hq:q=1\/q=2)
 (f:Model u₀ u₁ q) (window:ResidualWindow f)
 (kcap: ∀ i,f.k i<=3) (hi:f.WF<=5669630) (n3:(three f).card<=95320)
 (d:K[X][X]) (red:IsReduced ((f.F.coeff 1).coeff 4) d)
 (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
 (native: ∀ z∈S,Nonempty (NativeAt f z (P z) (Az z)))
 (gap: ∀ z∈S,G_val f.WF f.k (Az z)<82301)
 (pass:udx q ((f.WF:ℤ)-5242874) (count f.k 0) (count f.k 1) (count f.k 3) (exceptionalCount f) d.natDegree):
 FamilyPayment u₀ u₁ q S P Az (5939999900000000000*q+2097152*(42*q)):=by
 exact plan.pay valid priceWitness hq (priced q hq) f window kcap hi n3 d red S P Az native gap pass
end uAYU
end ProximityPrize.SubmissionBinaryLower
end
end UnitGroupOfCrossCompanionPayer6432
section UnitFourthCostLemmas52
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl (wY)
open ucZ ueS udH udR
open udD (G_val)
open ucF (cut)
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
namespace ueX
theorem uj1 (w s n:ℕ):
 moments w s n=
  (affineMoments w s n n 0,affineMoments w s n n 1,
   affineMoments w s n n 3,affineMoments w s n n 4):=by
 have hterm: ∀ d∈Finset.range n,
  momentsAt w s d=
   (ukP w s n d 0,ukP w s n d 1,
    ukP w s n d 3,ukP w s n d 4):=by
  intro d hd
  have hlt:d<n:=Finset.mem_range.mp hd
  have hcut:cut n d=0:=Nat.sub_eq_zero_of_le (Nat.le_of_lt hlt)
  have hdw:diagonalWidth s n d=gradeCount s d:=by
   simp[diagonalWidth,gradeCount,hcut]
  have hch:uqr w s n d=gradeCharge w s d:=by
   simp[uqr,usn,gradeCharge,hcut,hdw,gradeCount,
    Nat.mul_comm]
  simp[momentsAt,ukP,hdw,hch]
 have h1:(moments w s n).1=affineMoments w s n n 0:=by
  unfold moments affineMoments
  change (AddMonoidHom.fst ℕ (ℕ × ℕ × ℕ)) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h2:(moments w s n).2.1=affineMoments w s n n 1:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ (ℕ × ℕ)).comp (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))
   (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h3:(moments w s n).2.2.1=affineMoments w s n n 3:=by
  unfold moments affineMoments
  change ((AddMonoidHom.fst ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 have h4:(moments w s n).2.2.2=affineMoments w s n n 4:=by
  unfold moments affineMoments
  change ((AddMonoidHom.snd ℕ ℕ).comp ((AddMonoidHom.snd ℕ (ℕ × ℕ)).comp
   (AddMonoidHom.snd ℕ (ℕ × ℕ × ℕ)))) (∑ d∈Finset.range n,momentsAt w s d)=_
  rw[map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl (fun d hd=> by rw[hterm d hd];rfl)
 ext<;>assumption
theorem urQ {u₀ u₁:I->K} {q:ℕ} (f:Model u₀ u₁ q)
 (kcap: ∀ i,f.k i<=3) (Az:Finset I):
 (f.WF:ℤ)-1048574-(∑ i∈Az,(ucU.charge (f.k i):ℤ))=
  G_val f.WF f.k Az:=by
 have hterm (i:I):(ucU.charge (f.k i):ℤ)=
  (if f.k i=0 then (-1:ℤ) else 0)+(if f.k i=1 then 1 else 0) +
  (if f.k i=2 then 3 else 0)+(if 3<=f.k i then 5 else 0):=by
  have hk:=kcap i
  interval_cases h:f.k i<;>simp[ucU.charge]
 have hsum:(∑ i∈Az,(ucU.charge (f.k i):ℤ))=
  -((Az.filter fun i=> f.k i=0).card:ℤ)+((Az.filter fun i=> f.k i=1).card:ℤ) +
  3*((Az.filter fun i=> f.k i=2).card:ℤ)+5*((Az.filter fun i=> 3<=f.k i).card:ℤ):=by
  simp only[hterm,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,nsmul_eq_mul]
  ring
 unfold G_val
 rw[hsum]
 push_cast
 rw[show ((wY-1:ℕ):ℤ)=1048574 by decide]
 ring
end ueX
namespace ucb
theorem uwE {u₀ u₁:I->K} {q:ℕ} {S:Finset K}
 {P:K->K[X]} {Az:K->Finset I} {cap:ℕ} (h:S.card<=cap):
 FamilyPayment u₀ u₁ q S P Az cap:=by
 exact ⟨S,0,Fin.elim0,Fin.elim0,fun i=> Fin.elim0 i,Finset.subset_union_left,
  fun i=> Fin.elim0 i,by simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using h⟩
theorem uAES {u₀ u₁:I->K} {q:ℕ} {S V:Finset K}
 {P:K->K[X]} {Az:K->Finset I} {b c:ℕ}
 (sub:V ⊆ S)
 (a:FamilyPayment u₀ u₁ q V P Az b) (d:FamilyPayment u₀ u₁ q (S \ V) P Az c):
 FamilyPayment u₀ u₁ q S P Az (b+c):=by
 classical
 obtain ⟨E,m,H,f,u,v,t,x⟩:=a
 obtain ⟨F,n,J,g,U,Vv,T,Xb⟩:=d
 refine ⟨E∪F,m+n,Fin.append H J,Fin.append f g,?_,?_,?_,?_⟩
 ·intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  ·rw[Fin.append_left]
   exact (u k).trans sub
  ·rw[Fin.append_right]
   exact (U k).trans Finset.sdiff_subset
 ·intro z hz
  by_cases h:z∈V
  ·rcases Finset.mem_union.mp (v h) with e|e
   ·exact Finset.mem_union_left _ (Finset.mem_union_left _ e)
   obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.castAdd n i,Finset.mem_univ _,by rw[Fin.append_left];exact hi⟩)
  ·rcases Finset.mem_union.mp (Vv (Finset.mem_sdiff.mpr ⟨hz,h⟩)) with e|e
   ·exact Finset.mem_union_left _ (Finset.mem_union_right _ e)
   obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp e
   exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨Fin.natAdd m i,Finset.mem_univ _,by rw[Fin.append_right];exact hi⟩)
 ·intro i
  refine Fin.addCases (fun k=> ?_) (fun k=> ?_) i
  ·rw[Fin.append_left,Fin.append_left]
   exact t k
  ·rw[Fin.append_right,Fin.append_right]
   exact T k
 ·rw[Fin.sum_univ_add]
  simp only[Fin.append_left,Fin.append_right]
  have h:=Finset.card_union_le E F
  omega
end ucb
end ProximityPrize.SubmissionBinaryLower
end UnitFourthCostLemmas52
end
section
section UnitAbSpread60
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
section
attribute [local irreducible] Ndom
namespace Twin
variable {S:ubh D}
theorem uAll (f:Twin S) (y:K):
 op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
  (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2))=
   loc (ueL S)^4*f.E:=by
 obtain ⟨Δ,hd⟩:=(uiP _).mp
  (show (delta S).derivative=0 from uif _)
 have dd:Δ^2=delta S:=hd.symm
 rw[<-f.oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
  (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)=
  Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(Δ*C y)^4*(D.gj 2*Ndom) by
   rw[add_pow_char _ _ 2,<-dd]
   linear_combination Ndom*D.gj 1*(C y)^2*Δ^4*CharTwo.two_eq_zero (R:=K[X]),
  op_add,ukk _ _ _ _ (ufG _) (uku _),
  op_aM _ _ _ f.mh,mul_zero,add_zero]
variable (f:Twin S) {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F]
include f
omit f in
private theorem uCex {a n c e h j:ℤ}
 (ab:0<=a) (nb:0<=n) (nt:n<=1) (cb:0<=c) (eb:0<=e)
 (op:2*a-2-3*n<=e) (hc:a<=h+c)
 (sq:a+e=2*h\/a+e=n+2*j\/2*h<=a+e):
 a<=(if 0<a then n else 0)+c+e:=by
 split <;> omega
private theorem uDNY (i:K →+* F) (x:F)
 (hc:D.gj 2∣f.H*f.C0):
 v4 i x (D.gj 2)<=(if x∈uy2 i D then 1 else 0:ℤ) +
  v4 i x (loc (low D))+v4 i x f.C0+v4 i x f.E:=by
 have hn:=f.Hn
 have nn:=mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en
 have nv:=vnode i x
 have va:=vnn i x (D.gj 2)
 have nl:=vnn i x (loc (low D))
 have hc':=vdvd i x (mul_ne_zero hn f.cn) hc
 rw[vmul i x hn f.cn] at hc'
 have le:v4 i x (D.gj 2)<=(if 0<v4 i x (D.gj 2) then v4 i x Ndom else 0)+v4 i x f.C0+v4 i x f.E:=by
  refine uCex (j:=v4 i x f.J) va (vnn i x _) nv (vnn i x _) (vnn i x _) ?_ hc' ?_
  ·have op:=f.ve_bound i x
   have no:=vnn i x (loc (off S))
   omega
  have val:v4 i x (C f.μ*D.gj 2*f.E)=v4 i x (D.gj 2)+v4 i x f.E:=by
   rw[vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
    vmul i x (C_ne_zero.mpr f.mn) D.ucc,vconst,zero_add]
  by_cases jn:f.J=0
  ·have eq:=f.Hsq
   rw[jn,zero_pow (by decide:(2:ℕ)≠0),mul_zero,add_zero] at eq
   rw[eq,vpow i x hn] at val
   left;norm_num at val;exact val.symm
  have tr:=vtri i x nn (pow_ne_zero 2 hn) (mul_ne_zero ndomN (pow_ne_zero 2 jn)) f.Hsq
  rw[val,vpow i x hn,vmul i x ndomN (pow_ne_zero 2 jn),vpow i x jn] at tr
  norm_num at tr
  obtain ⟨lo,eq⟩:=tr
  by_cases same:2*v4 i x f.H=v4 i x Ndom+2*v4 i x f.J
  ·omega
  specialize eq same
  omega
 split
 ·split at le <;> omega
 ·rename_i miss
  by_contra! high
  apply miss
  exact u7m i x (by split at le <;> omega) (by split at le <;> omega)
   (by split at le <;> omega)
private theorem uDyu (i:K →+* F) (x:F)
 (hit:0<v4 i x (loc (Frame.ueZ D))):
 2*v4 i x (D.gj 2)<=v4 i x f.E:=by
 obtain ⟨vn,vt⟩:=Frame.ukH i x hit
 have te:=f.tE60 i x hit
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 obtain ⟨r,c,b,a⟩:=Frame.u5U (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
  (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.uAll (D.y j)
 have hn:op (D.gj 2) f.κ J≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have va:=vnn i x (loc (low D))
 have vb:=vnn i x (loc (off S))
 have vc:=vnn i x (loc (ueL S))
 have vs:=vsplit i x S
 have vj:4+2*v4 i x (loc (ueL S))<=v4 i x J:=by
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((a40 i x (delta S)).pow 2)
  have hv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  unfold J
  norm_num at hv
  omega
 have vo:=vop i x (D.gj 2) f.κ J hn
 have eq:=congrArg (v4 i x) he
 rw[vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at eq
 norm_num at eq
 omega
private theorem uDNZ (i:K →+* F) (x:F) (hc:D.gj 2∣f.H*f.C0):
 v4 i x (D.gj 2)+2*v4 i x (loc (Frame.ueZ D))<=
  (if x∈uy2 i D then 1 else 0:ℤ)+v4 i x f.C0+v4 i x f.E:=by
 have av:=vnn i x (D.gj 2)
 have cv:=vnn i x f.C0
 have ev:=vnn i x f.E
 have lv:=vnn i x (loc (low D))
 have ov:=vnn i x (loc (off S))
 have nv:=vnode i x
 have op:=f.ve_bound i x
 by_cases th:0<v4 i x (loc (Frame.ueZ D))
 ·obtain ⟨nt,tt⟩:=Frame.ukH i x th
  have et:=f.tE60 i x th
  have at1:=uBPg i x th
  have lz:v4 i x (loc (low D))=0:=by
   obtain ⟨j,hj,hx⟩:=vloc i x th
   by_contra q
   obtain ⟨k,hk,xx⟩:=vloc i x (A:=low D) (by omega)
   have eq:k=j:=BinaryIRSProfile.domain.injective (i.injective (xx.symm.trans hx))
   subst k
   have:=(Finset.mem_filter.mp hj).2
   have:=(Finset.mem_filter.mp hk).2
   omega
  rw[if_pos (u7m i x nt lz at1)]
  have tr:=f.uDyu i x th
  omega
 by_cases lz:v4 i x (loc (low D))=0
 ·have:=f.uDNY i x hc
  omega
 split <;>omega
private theorem uCHN (i:K →+* F) (hc:D.gj 2∣f.H*f.C0):
 (D.gj 2).natDegree+2*D.n3<=
  (tags47 D).card+f.C0.natDegree+f.E.natDegree:=by
 let b:=D.gj 2
 let s:=(b.map i).roots.toFinset ∪ ((loc (Frame.ueZ D)).map i).roots.toFinset
 have localBound (x:F) (_:x∈s):v4 i x b+2*v4 i x (loc (Frame.ueZ D))<=(if x∈uy2 i D then 1 else 0:ℤ) +
  v4 i x f.C0+v4 i x f.E:=f.uDNZ i x hc
 have ms:(∑ x∈s,(if x∈uy2 i D then 1 else 0:ℤ))<=(tags47 D).card:=by
  rw[<- Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have ss:(s.filter fun x=> x∈uy2 i D) ⊆ uy2 i D:=fun _ hx=> (Finset.mem_filter.mp hx).2
  have sc:=Finset.card_le_card ss
  have mc:(uy2 i D).card<=(tags47 D).card:=Finset.card_image_le
  omega
 have h:=Finset.sum_le_sum localBound
 simp only [Finset.sum_add_distrib,<-Finset.mul_sum,vFull i b s Finset.subset_union_left,
  vFull i (loc (Frame.ueZ D)) s Finset.subset_union_right,Frame.urk] at h
 have l:=vSum i (loc (low D)) s
 have c:=vSum i f.C0 s
 have e:=vSum i f.E s
 change b.natDegree+2*D.n3<=_
 omega
omit f in
private theorem uz8 {t l v d u T e c s a:ℤ}
 (cap:Caps t l v d u T e)
 (cd:c+d+2*u+T+5<=2*t+2*l)
 (bound:a+2*v<=s+c+e) (top:a<=t)
 (slack:e<=2*a+t-2097156+2*(d+2*(l+u)+T))
 (price:6*t+8*l+s-6*v<2097166):False:=by
 have syz:=cap.syz
 clear * - syz cd bound top slack price
 omega
theorem uCAX (i:K →+* F) (price:6*cost D+8*(D.n0+D.n1)+(tags47 D).card<2097166+6*D.n3)
 (nz:f.C0.derivative≠0):False:=by
 have hc:D.gj 2 ∣ f.H*f.C0:=by
  refine ⟨loc (off S)^2*f.Δ*loc (low D)*f.B*f.C0.derivative,?_⟩
  apply mul_left_cancel₀ f.γn
  rw[<-mul_assoc (C f.γ) f.H,f.HK nz,<-f.dd]
  linear_combination (loc (off S))^2*f.Δ*(f.KC nz)
 have upper:=f.uCHN i hc
 have cd:=f.cd
 have l:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 apply uz8 (a:=((D.gj 2).natDegree:ℤ)) (c:=(f.C0.natDegree:ℤ)) (s:=((tags47 D).card:ℤ))
  f.cap
 ·exact_mod_cast cd
 ·exact_mod_cast upper
 ·exact_mod_cast (degABC D).1
 ·exact f.slack
 ·rw[l];clear * - price;omega
end Twin
end
section
open ucb
theorem tags_small {u₀ u₁:I->K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
 (cap: ∀ i,d.D.k i<=3) (charge:uc1.charge f<285963):
 (tags47 d.D).card<=285962:=by
 have sub:tags47 d.D ⊆ uc1.exceptions f ∪ uc1.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 unfold uc1.charge at charge
 omega
theorem uCXU (D:ubN) (κ:K[X]) (mid:D.gj 1=0)
 (sh:cost D+2*(D.n0+D.n1)<529399)
 (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree<=0):
 op (D.gj 2) κ (Ndom*D.gj 0)=0:=by
 by_contra hn
 let T:=ugY D
 have dv (i:I) (hi:i∈T):(X-C (BinaryIRSProfile.domain i))^4 ∣
  op (D.gj 2) κ (Ndom*D.gj 0):=by
  have d:2<=D.k i:=(Finset.mem_filter.mp hi).2
  have h:=u42 (D.gj 2) (D.gj 1) (D.gj 0) 1 (C (D.y i)) Ndom κ mh
   (by simp) (BinaryIRSProfile.domain i) (D.y i) (ujw i) (by simp)
   (by simp[mid]) ((pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (recv47 D i))
  simpa [mid] using h
 have low:=utE T BinaryIRSProfile.domain
  BinaryIRSProfile.domain.injective _ hn (fun _=> 4) dv
 simp only[Finset.sum_const,smul_eq_mul,T,uk0] at low
 have ub:=op_degree (D.gj 2) κ (Ndom*D.gj 0) (cost D) (2097152+(D.gj 0).natDegree)
  (degABC D).1 kd (by exact natDegree_mul_le.trans (by rw[udu]))
 have c:=(degABC D).2.2
 have card:=D.n_sum_eq_N
 have few:=D.uA9K
 norm_num[wY,N] at c card few
 unfold cost at *
 norm_num[wY] at *
 omega
theorem uA83 (S:ubh D) (κ:K[X]) (mid:D.gj 1=0)
 (sh:cost D+2*(D.n0+D.n1)<529399)
 (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree<=0):
 OpSite S κ=0:=by
 unfold OpSite
 rw[mid,zero_mul,zero_add,<-mul_assoc,mul_comm (Ndom*D.gj 0),
  ukk _ _ _ _ (uc9 _) (by rw[ulk,uif];simp),
  uCXU D κ mid sh mh kd,mul_zero]
theorem uCcm (cross:upf D) (S:ubh D) (p0:S.P0=0) (κ:K[X])
 (sh:1000*cost D+1278*(D.n0+D.n1)<=317445000+1210*D.n3)
 (sh63:1000*cost D+1266*(D.n0+D.n1)<=317835000+1186*D.n3)
 (wrBound:1000*cost D+1275*(D.n0+D.n1)<=317547000+1200*D.n3)
 (plane:cost D+2*(D.n0+D.n1)<529399) (small:2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)->((tags47 D).card+2*D.n3<=286500/\
  1000000*cost D+1314982*(D.n0+D.n1)+74678*(tags47 D).card<=325577000000+1164833*D.n3/\
  1000000*cost D+1292194*(D.n0+D.n1)+56127*(tags47 D).card<=322107000000+1179217*D.n3/\
  1000000*cost D+1334532*(D.n0+D.n1)+141921*(tags47 D).card<=341761000000+1049620*D.n3))
 (mh:hasseDeriv 2 Ndom=κ*Ndom.derivative) (kd:κ.natDegree<=0):
 OpSite S κ=0:=by
 by_cases mid:D.gj 1=0
 ·exact uA83 S κ mid plane mh kd
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=uABN mid plane
 by_contra h
 obtain ⟨f⟩:=uCGd S p q r κ p0 p2 q2 r2 sh sh63 mh kd h
 have fn:f.q≠0:=by
  intro z
  apply uAGj mid plane
  rw[<-f.q2,z,zero_pow (by decide)]
 obtain ⟨a⟩:=f.uCer cross mid fn
 apply a.noPanel (algebraMap K (AlgebraicClosure K)) (by rw[loc_deg,low_card];exact_mod_cast wrBound)
 apply small
 have xs:=f.cap.syz
 have high:=f.cap.high
 have raw:=f.cap.raw
 rw[loc_deg,low_card] at xs raw
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
open ucb
open ucg (count)
attribute [local irreducible] Ndom
section
theorem Twin.deriv_zero {S:ubh D} (f:Twin S) (price:6*cost D+8*(D.n0+D.n1)+(tags47 D).card<2097166+6*D.n3):
 f.C0.derivative=0:=by
 by_contra nz
 exact f.uCAX (algebraMap K (AlgebraicClosure K)) price nz
theorem form47 (D:ubN) (cross:upf D)
 (sh:1000*cost D+1278*(D.n0+D.n1)<=317445000+1210*D.n3)
 (sh63:1000*cost D+1266*(D.n0+D.n1)<=317835000+1186*D.n3)
 (wrBound:1000*cost D+1275*(D.n0+D.n1)<=317547000+1200*D.n3)
 (plane:cost D+2*(D.n0+D.n1)<529399) (small:2097163+11*D.n3<=7*cost D+8*(D.n0+D.n1)->((tags47 D).card+2*D.n3<=286500/\
  1000000*cost D+1314982*(D.n0+D.n1)+74678*(tags47 D).card<=325577000000+1164833*D.n3/\
  1000000*cost D+1292194*(D.n0+D.n1)+56127*(tags47 D).card<=322107000000+1179217*D.n3/\
  1000000*cost D+1334532*(D.n0+D.n1)+141921*(tags47 D).card<=341761000000+1049620*D.n3)):
 utS D:=by
 intro S
 by_cases gate:u1W S
 ·exact Or.inl gate
 obtain ⟨κ,kd,mh⟩:=u7l
 have pass:OpSite S κ=0->u1W S:=fun h=> ⟨κ,kd,mh,h⟩
 by_cases p0:S.P0=0
 ·exact Or.inl (pass (uCcm cross S p0 κ sh sh63 wrBound plane small mh kd))
 by_cases mid:D.gj 1=0
 ·exact Or.inl (pass (uA83 S κ mid plane mh kd))
 obtain ⟨p,q,r,qn,p2,q2,r2⟩:=uABN mid plane
 by_cases hn:OpSite S κ=0
 ·exact Or.inl (pass hn)
 obtain ⟨f⟩:=twin47 cross S p q r κ p0 p2 q2 r2 mid qn sh wrBound sh63 mh kd hn
 refine Or.inr ⟨p0,?_,mid,gate⟩
 intro sq
 unfold u9a at sq
 have coeff:C (Ndom.coeff 1)=C f.μ:=ue4.1.symm.trans f.md
 rw[coeff,<-f.q2] at sq
 have eq:(f.q*loc (low D))^2=C f.μ*D.gj 2*f.m:=by
  apply mul_left_cancel₀ ndomN
  linear_combination -(loc (low D))^2*sq+C f.μ*D.gj 2*f.mm
 have kill:Ndom*f.g^2=0:=by linear_combination eq-f.qq
 exact mul_ne_zero ndomN (pow_ne_zero _ f.gn) kill
open ucu (exceptionalCount)
open udj (regular)
theorem uDhl {u₀ u₁:I->K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
 (cap: ∀ i,d.D.k i<=3):
 (tags47 d.D).card<=exceptionalCount f+count f.k 3:=by
 have sub:tags47 d.D ⊆ uc1.exceptions f ∪ uc1.forced f:=by
  intro i hi
  obtain ⟨hb,ha⟩:=(Finset.mem_filter.mp hi).2
  have hc:=cap i
  by_cases h:d.D.k i=2
  ·refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d.orders ▸ h,?_⟩)
   exact (d.slopeFibre i).mp ((uAB6 (D:=d.D) i (by omega)
    (by omega)).mpr ⟨ha,upT (D:=d.D) i hb⟩)
  ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw[<-d.orders];omega⟩)
 have:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
 let B:=Finset.univ.filter (fun i:I=> f.k i=2)
 have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
 have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
  unfold B uc1.exceptions
  rw[Finset.filter_filter]
 have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
  unfold B regular
  rw[Finset.filter_filter]
 rw[e,r] at eq
 have he:exceptionalCount f=B.card-(regular f).card:=rfl
 change (tags47 d.D).card<=(uc1.exceptions f).card+count f.k 3 at this
 omega
theorem uCZS {u₀ u₁:I->K} {q:ℕ} {f:ucZ.Model u₀ u₁ q}
 (charge:uc1.charge f<285963)
 (short:1000*(f.WF-5242874)+1278*(2*count f.k 0+count f.k 1)<=317345000+1210*count f.k 3)
 (short63:1000*(f.WF-5242874)+1266*(2*count f.k 0+count f.k 1)<=317735000+1186*count f.k 3)
 (wr72:1000*(f.WF-5242874)+1275*(2*count f.k 0+count f.k 1)<=317447000+1200*count f.k 3)
 (pl:f.WF-5242874+2*(count f.k 0+count f.k 1)<=529398)
 (save:2097163+11*count f.k 3<=7*(f.WF-5242874)+8*(count f.k 0+count f.k 1)->
  (1000000*(f.WF-5242874)+1314982*(count f.k 0+count f.k 1)+74678*(exceptionalCount f+count f.k 3)<=325577000000+1164833*count f.k 3/\
   1000000*(f.WF-5242874)+1292194*(count f.k 0+count f.k 1)+56127*(exceptionalCount f+count f.k 3)<=322107000000+1179217*count f.k 3/\
   1000000*(f.WF-5242874)+1334532*(count f.k 0+count f.k 1)+141921*(exceptionalCount f+count f.k 3)<=341761000000+1049620*count f.k 3))
 {z:K} {P:K[X]} {Az:Finset I} (d:NativeAt f z P Az)
 (cap: ∀ i,d.D.k i<=3) (cross:upf d.D):utS d.D:=by
 have hc: ∀i,f.k i<=3:=fun i=> d.orders ▸ cap i
 have hs:=ucg.ueQ d hc
 have wc:cost d.D=f.WF-5242874:=by
  rw[cost,d.weight]
  exact Nat.succ_sub_succ_eq_sub f.WF 5242874
 refine form47 _ cross ?_ ?_ ?_ ?_ ?_
 ·rw[wc,hs.1,hs.2.1,hs.2.2.2];clear * - short;omega
 ·rw[wc,hs.1,hs.2.1,hs.2.2.2];clear * - short63;omega
 ·rw[wc,hs.1,hs.2.1,hs.2.2.2];clear * - wr72;omega
 ·rw[wc,hs.1,hs.2.1];exact Nat.lt_succ_of_le pl
 ·rw[wc,hs.1,hs.2.1,hs.2.2.2]
  intro j
  obtain ⟨a,b,c⟩:=save j
  have tg:=uDhl d cap
  have ch:exceptionalCount f+3*count f.k 3<=285962:=by
   let B:=Finset.univ.filter (fun i:I=> f.k i=2)
   have eq:=Finset.card_filter_add_card_filter_not (s:=B) (ueK.exceptional f)
   have e:B.filter (ueK.exceptional f)=uc1.exceptions f:=by
    unfold B uc1.exceptions
    rw[Finset.filter_filter]
   have r:B.filter (fun i=> ¬ ueK.exceptional f i)=regular f:=by
    unfold B regular
    rw[Finset.filter_filter]
   rw[e,r] at eq
   change (uc1.exceptions f).card+3*count f.k 3<285963 at charge
   change B.card-(regular f).card+3*count f.k 3<=285962
   clear * - eq charge
   omega
  exact ⟨by clear * - ch tg;omega,by clear * - a tg;omega,
   by clear * - b tg;omega,by clear * - c tg;omega⟩
end
namespace Twin
variable {S:ubh D}
variable {F:Type*} [Field F] [CharP F 2] (f:Twin S) (i:K →+* F) (x:F)
theorem uAX1:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2<=v4 i x f.E:=by
 have n:=vnode i x
 have hs:=vsplit i x S
 have nl:=vnn i x (loc (low D))
 have no:=vnn i x (loc (off S))
 have nn:=vnn i x f.E
 suffices b:2*v4 i x (D.gj 2)-2<=v4 i x f.E by omega
 by_cases high:0<v4 i x (loc (ueL S))
 ·obtain ⟨j,hj,hx⟩:=vloc i x high
  obtain ⟨mem,jk⟩:=Finset.mem_filter.mp hj
  have val:=uvu S mem
  have rr:At4 i x (S.R+delta S*C (D.y j)) 1:=by
   intro nz
   have pos:0<v4 i x (S.R+delta S*C (D.y j)):=by
    apply (vroot i x nz).mpr
    rw[hx,veval,eval_add,eval_mul,eval_C,val]
    simp[delta,CharTwo.add_self_eq_zero]
   omega
  let ℓ:=X-C (BinaryIRSProfile.domain j)
  have ln:ℓ≠0:=X_sub_C_ne_zero _
  have lt:0<v4 i x ℓ:=by
   apply (vroot i x ln).mpr
   rw[hx,veval];simp[ℓ]
  have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
   intro gn
   have h:=vdvd i x gn d
   rw[vpow i x ln] at h
   exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans h
  have aa:=div 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-1)).trans (recv47 D j))
  have bb:=div 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-3)).trans
   (ujA.ul2 (D:=D) j))
  let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
  have he:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.uAll (D.y j)
  have hn:op (D.gj 2) f.κ J≠0:=by rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
  have jn:J≠0:=by intro z;simp[z,op] at hn
  have jv:At4 i x J 4:=by
   have a1:=bb.mul (rr.pow 2)
   have b1:=aa.mul ((a40 i x (delta S)).pow 2)
   norm_num at a1 b1
   exact ((a4 i x Ndom).mul (a1.add b1)).weaken (by omega)
  have j4:=jv jn
  have ov:=vop i x (D.gj 2) f.κ J hn
  rw[he,vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at ov
  norm_num at ov
  omega
 have nz:=mul_ne_zero (pow_ne_zero 4 (udS (ueL S))) f.en
 have hd:OpSite S f.κ≠0:=f.oe ▸ nz
 let J:=Ndom*(D.gj 1*S.R^2+D.gj 0*(S.p.comp (X^2))^2)
 have ho:2*v4 i x (D.gj 2)-2+v4 i x J<=v4 i x (OpSite S f.κ):=vop i x (D.gj 2) f.κ J hd
 have:=vnn i x J
 rw[f.oe,vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at ho
 norm_num at ho
 omega
include f in
theorem even60:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+8*(D.n3:ℤ)<=
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset
 have odd:=unq j (D.gj 2) D.ucc M Finset.Subset.rfl
 have val:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[odd,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.uAX1 j x)).trans (vSum j f.E M)
 rw[Finset.sum_sub_distrib,val,vFull j _ M Finset.Subset.rfl] at h
 have bd:=(degABC D).1
 have b:=f.slack
 have d:=f.cap.syz
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
private theorem uCdG {a κ J g:K[X]} (ag:g^2∣a) (jg:g^6∣J):
 g^10∣op a κ J:=by
 obtain ⟨u,rfl⟩:=ag
 obtain ⟨w,rfl⟩:=jg
 rw[show g^6*w=g^2*(g^4*w) by ring,ujV.u0w,
  ukk _ _ _ _ (ufG _) (uku _)]
 exact ⟨op u κ w,by ring⟩
private theorem uBCU {p:K[X]} (pn:p≠0) (y:K) (hy:x=i y)
 (m:ℕ) (hm:(m:ℤ)<=v4 i x p):(X-C y)^m∣p:=by
 apply (le_rootMultiplicity_iff pn).mp
 rw[eq_rootMultiplicity_map i.injective,<-hy]
 unfold v4 mult at hm
 exact Int.ofNat_le.mp hm
theorem uA2d:
 v4 i x (D.gj 2)-v4 i x (D.gj 2)%2+3*v4 i x (loc (Frame.ueZ D))<=v4 i x f.E:=by
 by_cases hit:0<v4 i x (loc (Frame.ueZ D))
 case neg => have h:=f.uAX1 i x;omega
 obtain ⟨vn,vt⟩:=Frame.ukH i x hit
 have te:=f.tE60 i x hit
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 obtain ⟨j,hj,hx⟩:=vloc i x hit
 obtain ⟨r,c,b,a⟩:=Frame.u5U (S:=S) i x bn j hx (Finset.mem_filter.mp hj).2
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
  (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.uAll (D.y j)
 have hn:op (D.gj 2) f.κ J≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have va:=vnn i x (loc (low D))
 have vb:=vnn i x (loc (off S))
 have vc:=vnn i x (loc (ueL S))
 have vs:=vsplit i x S
 have vj:4+2*v4 i x (loc (ueL S))<=v4 i x J:=by
  have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
  have c2:=c.mul ((a40 i x (delta S)).pow 2)
  have hv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
  unfold J
  norm_num at hv
  omega
 have vo:=vop i x (D.gj 2) f.κ J hn
 have eq:=congrArg (v4 i x) he
 rw[vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at eq
 norm_num at eq
 by_cases special:v4 i x (D.gj 2)=2/\v4 i x (loc (ueL S))=1
 case neg => omega
 let g:=X-C (BinaryIRSProfile.domain j)
 have gn:g≠0:=X_sub_C_ne_zero _
 have gt:0<v4 i x g:=by
  apply (vroot i x gn).mpr
  rw[hx,veval];simp[g]
 have dv:g^10∣op (D.gj 2) f.κ J:=uCdG
  (uBCU i x D.ucc _ hx 2 (by omega))
  (uBCU i x jn _ hx 6 (by omega))
 have w:=vdvd i x hn dv
 rw[vpow i x gn] at w
 norm_num at w
 omega
include f in
theorem even67:
 (cost D:ℤ)-(denominator (D.gj 2)).natDegree+2097166+11*(D.n3:ℤ)<=
  7*cost D+8*((D.n0:ℤ)+D.n1):=by
 let j:=algebraMap K (AlgebraicClosure K)
 let M:=((D.gj 2).map j).roots.toFinset ∪ ((loc (Frame.ueZ D)).map j).roots.toFinset
 have odd:=unq j (D.gj 2) D.ucc M Finset.subset_union_left
 have val:(∑x∈M,v4 j x (D.gj 2)%2)=((denominator (D.gj 2)).natDegree:ℤ):=by
  rw[odd,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  unfold v4 mult
  omega
 have h:=(Finset.sum_le_sum (s:=M) (fun x _=>f.uA2d j x)).trans (vSum j f.E M)
 rw[Finset.sum_add_distrib,Finset.sum_sub_distrib,val,vFull j _ M Finset.subset_union_left,
  <- Finset.mul_sum,vFull j _ M Finset.subset_union_right,Frame.urk] at h
 have bd:=(degABC D).1
 have b:=f.slack
 have d:=f.cap.syz
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 omega
end Twin
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end UnitAbSpread60
section UnitGroupOfFourthMatrixJets47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
noncomputable def zc47 (q:ℕ) (z:K):K[X]:=C (z^q)^2
noncomputable def ugz (x a b c d:K[X]):K[X]:=a+x*b+x^2*c+x^3*d
theorem uoh {q:ℕ} (hq:q=1\/q=2) {y z:K} (h:y≠z):
 IsUnit (zc47 q y-zc47 q z):=by
 rw[zc47,zc47,<- map_pow,<- map_pow,<- map_sub,isUnit_C,isUnit_iff_ne_zero,sub_ne_zero]
 intro eq
 have e:y^q=z^q:=frobenius_inj K 2 (by simpa only [frobenius_def] using eq)
 rcases hq with rfl|rfl
 ·exact h (by simpa only [pow_one] using e)
 exact h (frobenius_inj K 2 (by simpa only [frobenius_def] using e))
theorem uAnd (q:ℕ) (z:K):zc47 q z=C ((z^q)^2):=(map_pow _ _ _).symm
theorem upZ (q:ℕ) (z:K):(zc47 q z).natDegree=0:=by
 rw[uAnd,natDegree_C]
theorem uAsl {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:4<=S.card)
 (P:K[X]->Prop) (sub: ∀{u v},P u->P v->P (u-v))
 (mul: ∀(x:K[X]) {u},x.natDegree=0->P u->P (x*u))
 (cancel: ∀ {x u},IsUnit x->P (x*u)->P u)
 {a b c d:K[X]} (f: ∀ z∈S,P (ugz (zc47 q z) a b c d)):
 P a/\P b/\P c/\P d:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have f2: ∀ z∈S.erase i,P (b+zc47 q i*c+(zc47 q i)^2*d+
  zc47 q z*(c+zc47 q i*d)+(zc47 q z)^2*d):=by
  intro z hz
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hz
  apply cancel (uoh hq n)
  convert sub (f z m) (f i hi) using 1
  unfold ugz
  ring
 have h2:=Finset.card_erase_of_mem hi
 obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have f1: ∀ z∈(S.erase i).erase j,P (c+zc47 q i*d+zc47 q j*d+zc47 q z*d):=by
  intro z hz
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hz
  apply cancel (uoh hq n)
  convert sub (f2 z m) (f2 j hj) using 1
  ring
 have h1:=Finset.card_erase_of_mem hj
 obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have h0:=Finset.card_erase_of_mem hk
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain ⟨n,m⟩:=Finset.mem_erase.mp hl
 have hd:P d:=by
  apply cancel (uoh hq n)
  convert sub (f1 l m) (f1 k hk) using 1
  ring
 have dp: ∀ z,P (zc47 q z*d):=fun z=> mul _ (upZ q z) hd
 have hc:P c:=by
  convert sub (sub (sub (f1 k hk) (dp k)) (dp j)) (dp i) using 1
  ring
 have hb:P b:=by
  convert sub (sub (sub (sub (sub (f2 j hj) (mul _ (upZ q j) (dp j)))
   (mul _ (upZ q j) (dp i))) (mul _ (upZ q j) hc))
   (mul _ (upZ q i) (dp i))) (mul _ (upZ q i) hc) using 1
  ring
 refine ⟨?_,hb,hc,hd⟩
 convert sub (sub (sub (f i hi) (mul _ (upZ q i) hb))
  (mul _ (upZ q i) (mul _ (upZ q i) hc)))
  (mul _ (upZ q i) (mul _ (upZ q i) (dp i))) using 1
 unfold ugz
 ring
theorem u4A {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:4<=S.card)
 {M a b c d:K[X]} (f: ∀ z∈S,M∣ugz (zc47 q z) a b c d):
 M∣a/\M∣b/\M∣c/\M∣d:=
 uAsl hq hs (fun u=> M∣u) (fun u v=> dvd_sub u v)
  (fun x _ _ h=> dvd_mul_of_dvd_right h x) (fun n=> n.dvd_mul_left.mp) f
theorem uwj {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:4<=S.card)
 {n:ℕ} {a b c d:K[X]} (f: ∀z∈S,(ugz (zc47 q z) a b c d).natDegree<=n):
 a.natDegree<=n/\b.natDegree<=n/\c.natDegree<=n/\d.natDegree<=n:=by
 refine uAsl hq hs (fun u=> u.natDegree<=n)
  (fun {u v} hu hv=> (natDegree_sub_le u v).trans (max_le hu hv)) ?_ ?_ f
 ·intro x u hx hu
  exact (natDegree_mul_le.trans (by omega):(x*u).natDegree<=n)
 ·intro x u hx hu
  by_cases hz:u=0
  ·simp[hz]
  rw[natDegree_mul hx.ne_zero hz] at hu
  omega
private theorem uAco {q:ℕ} (hq:q=1\/q=2) {S:Finset K}
 (i:K) (F:K->K[X]):
 ∃ G:K->K[X],∀ z∈S.erase i,F i+(zc47 q z-zc47 q i)*G z=F z:=by
 have e: ∀ z,∃ v:K[X],z∈S.erase i->F i+(zc47 q z-zc47 q i)*v=F z:=by
  intro z
  by_cases h:z∈S.erase i
  ·obtain ⟨v,hv⟩:=(show zc47 q z-zc47 q i∣F z-F i from (uoh hq (Finset.mem_erase.mp h).1).dvd)
   exact ⟨v,fun _=> by rw[<-hv];abel⟩
  exact ⟨0,fun h'=> (h h').elim⟩
 choose G h using e
 exact ⟨G,h⟩
theorem uBjw {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:4<=S.card) (F:K->K[X]):
 ∃ a b c d:K[X],∃ U⊆S,4<=U.card/\∀ z∈U,ugz (zc47 q z) a b c d=F z:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have h2:=Finset.card_erase_of_mem hi
 obtain ⟨j,hj⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have h1:=Finset.card_erase_of_mem hj
 obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase j).card)
 have h0:=Finset.card_erase_of_mem hk
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<(((S.erase i).erase j).erase k).card)
 obtain ⟨G,hg⟩:=uAco (S:=S) hq i F
 obtain ⟨H,hh⟩:=uAco (S:=S.erase i) hq j G
 obtain ⟨J,hu⟩:=uAco (S:=(S.erase i).erase j) hq k H
 simp only[Finset.mem_erase] at hj hk hl
 let c:=H k-zc47 q k*J l
 let a:=G j-zc47 q j*c
 let b:=c-zc47 q j*J l
 refine ⟨F i-zc47 q i*a,a-zc47 q i*b,b-zc47 q i*J l,J l,{i,j,k,l},?_,?_,?_⟩
 ·intro z hz
  simp only[Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with h|h|h|h<;>subst z
  exact hi
  exact hj.2
  exact hk.2.2
  exact hl.2.2.2
 ·have ij:=Ne.symm hj.1
  have ik:=Ne.symm hk.2.1
  have il:=Ne.symm hl.2.2.1
  have jk:=Ne.symm hk.1
  have jl:=Ne.symm hl.2.1
  have kl:=Ne.symm hl.1
  simp[ij,ik,il,jk,jl,kl]
 intro z hz
 have pack:ugz (zc47 q z) (F i-zc47 q i*a) (a-zc47 q i*b) (b-zc47 q i*J l) (J l)=
  F i+(zc47 q z-zc47 q i)*(G j+(zc47 q z-zc47 q j)*(H k+(zc47 q z-zc47 q k)*J l)):=by
  unfold ugz a b c
  ring
 rw[pack]
 simp only[Finset.mem_insert,Finset.mem_singleton] at hz
 rcases hz with h|h|h|h<;>subst z
 ·simp
 ·simp only[sub_self,zero_mul,add_zero]
  exact hg _ (Finset.mem_erase.mpr hj)
 ·rw[sub_self,zero_mul,add_zero,hh _ (by simpa only [Finset.mem_erase] using hk)]
  exact hg _ (Finset.mem_erase.mpr hk.2)
 ·rw[hu _ (by simpa only [Finset.mem_erase] using hl),
   hh _ (by simpa only [Finset.mem_erase] using hl.2)]
  exact hg _ (Finset.mem_erase.mpr hl.2.2)
end
section
open ubi ubw
private theorem dcontact (D:ubN):
 D.f0.eval D.P+D.P.derivative*D.f1.eval D.P=0:=by
 have hFdeg:D.F.natDegree<=1:=by
  unfold F
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun e _=> ?_)
  dsimp only[Function.comp_apply]
  have hm:=(uew wY D.W_F 1 D.hwY_pos e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).mp e.2
  refine natDegree_mul_le.trans ?_
  have h1:(cC (D.f_coord e)).natDegree=0:=by unfold cC;simp
  have h2:(ucS (A:=Fld) e.1).natDegree<=e.1.1+e.1.2.1:=by
   unfold ucS cR cY cX
   refine natDegree_mul_le.trans ?_
   have hb:((C X^2:ContactPoly Fld)^e.1.2.2.1).natDegree=0:=by
    rw[<- map_pow,<- map_pow,natDegree_C]
   rw[hb,add_zero]
   refine natDegree_mul_le.trans ?_
   have ha:((C (C X)^2:ContactPoly Fld)^e.1.2.2.2).natDegree=0:=by
    rw[<- map_pow,<- map_pow,natDegree_C]
   rw[ha,add_zero]
   refine natDegree_mul_le.trans (Nat.add_le_add (natDegree_X_pow_le _) ?_)
   refine natDegree_pow_le.trans ?_
   have hlin:(C X+C (C X)*X:ContactPoly Fld).natDegree<=1:=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
   simpa only [mul_one] using (Nat.mul_le_mul_left e.1.2.1 hlin)
  omega
 have hv:evalContact D.F D.P=0:=by unfold F;exact D.hFvan
 rw[uAnn.uAuP D.F hFdeg] at hv
 rw[mul_comm D.P.derivative];unfold f0 f1;exact hv
theorem fp_eq (D:ubN):
 D.f1.eval D.P=D.gj 2*D.P^4+D.gj 1*D.P^2+D.gj 0:=by
 rw[D.umE,Fin.sum_univ_three]
 norm_num[eval_add,eval_mul,eval_C,eval_X]
 ring
theorem up_fp (S:ubh D):(S.UP*D.f1.eval D.P).derivative=0:=by
 have one (j:Fin 3):(S.UP*D.gj j).derivative=
  delta S*((D.Pj j).comp (X^2)+D.P*(D.Bj j).comp (X^2)+D.P.derivative*D.gj j):=by
  rw[UP,add_mul,mul_comm S.R,derivative_add,uk2,derivative_mul,
   derivative_mul,uif,ulj]
  unfold delta;ring
 have two:=dcontact D
 rw[D.uwq,Fin.sum_univ_three,fp_eq] at two
 norm_num[eval_add,eval_mul,eval_C,eval_X] at two
 rw[fp_eq,mul_add,mul_add,<-mul_assoc,<-mul_assoc S.UP,
  derivative_add,derivative_add,derivative_mul,ufG,one,
  derivative_mul,uc9,one,one]
 linear_combination delta S*two
noncomputable def fits47 (S:ubh D):=ueL S ∩ D.Az
structure Shift (S:ubh D) where
 L0:K[X]
 T0:K[X]
 ln:L0≠0
 tn:T0≠0
 lu:S.UP=loc (fits47 S)*L0
 tf:D.f1.eval D.P=loc (fits47 S)^3*T0
 ltflat:(L0*T0).derivative=0
 ld:(loc (fits47 S)).natDegree+L0.natDegree<=(delta S).natDegree+wY+over47 S
 td:3*(loc (fits47 S)).natDegree+T0.natDegree<=4*wY+cost D
theorem umv (S:ubh D):Nonempty (Shift S):=by
 have lu:loc (fits47 S)∣S.UP:=by
  rw[<-pow_one (loc (fits47 S))]
  apply umV
  intro j h
  obtain ⟨u,a⟩:=Finset.mem_inter.mp h
  rw[pow_one]
  exact S.uAt9 j a (Finset.mem_filter.mp (Finset.mem_filter.mp u).1).2
 have tf:loc (fits47 S)^3∣D.f1.eval D.P:=by
  apply umV
  intro j h
  obtain ⟨u,a⟩:=Finset.mem_inter.mp h
  have:=(Finset.mem_filter.mp u).2
  exact (pow_dvd_pow _ (by omega:3<=2*D.k j-1)).trans (D.uABc j a)
 obtain ⟨L0,hL⟩:=lu
 obtain ⟨T0,hT⟩:=tf
 have an:=udS (fits47 S)
 have ln:=right_ne_zero_of_mul (show loc (fits47 S)*L0≠0 by rw[<-hL];exact S.UP_ne_zero)
 have tn:=right_ne_zero_of_mul (show loc (fits47 S)^3*T0≠0 by rw[<-hT];exact D.u0K)
 refine ⟨⟨L0,T0,ln,tn,hL,hT,?_,?_,?_⟩⟩
 ·have eq:=up_fp S
  rw[hL,hT,show loc (fits47 S)*L0*(loc (fits47 S)^3*T0)=loc (fits47 S)^4*(L0*T0) by ring,
   derivative_mul,ufG,zero_mul,zero_add] at eq
  exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ an)
 ·have e:=S.uCZF
  rw[hL,natDegree_mul an ln] at e
  unfold delta over47;unfold delta
  rw[ujX];omega
 ·have e:=D.uAGb
  rw[hT,natDegree_mul (pow_ne_zero _ an) tn,natDegree_pow] at e
  have:=D.hWF_lo
  unfold cost;norm_num[wY] at *;omega
end
section
set_option maxHeartbeats 650000
open ucb
structure ubr (S:Finset K) (q:ℕ) where
 a:K->K[X]
 b:K->K[X]
 c:K->K[X]
 H:K[X]
 Y0:K[X]
 Y1:K[X]
 hn:H≠0
 hd:1984591<=H.natDegree
 hu:H.natDegree<=2097152
 hs:Squarefree H
 an: ∀ z∈S,a z≠0
 ad: ∀ z∈S,(a z).natDegree<=373008
 bd: ∀ z∈S,(b z).natDegree<=373008
 cd: ∀ z∈S,(c z).natDegree<=4567308
 cf: ∀z∈S,(c z).natDegree<=2470156+H.natDegree
 fit: ∀ z∈S,H^3∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
 support: ∀ z∈S,(a z).natDegree+1724144<=H.natDegree
 noRoot: ∀ z∈S,∀ N T:K[X],T≠0->a z*N^4+H*b z*T^2*N^2+c z*T^4=0->False
 roots52:K[X]
 rootRows52:∀z∈S,roots52∣a z/\roots52^2∣b z/\
  (a z).natDegree<=(min 326290 (317345+21*roots52.natDegree/100))+roots52.natDegree/\(b z).natDegree<=(min 326290 (317345+21*roots52.natDegree/100))+roots52.natDegree
 support53:∀z∈S,(a z).natDegree+2097152<=(min 326290 (317345+21*roots52.natDegree/100))+roots52.natDegree+H.natDegree
 cf60:∀z∈S,(c z).natDegree<=2097148+(min 326290 (317345+21*roots52.natDegree/100))+roots52.natDegree+H.natDegree
 rootsHigh64:∀ z∈S,roots52∣H
 fit67:∀z∈S,H^3*roots52^2∣c z+a z*(Y0+C (z^q)*Y1)^4+H*b z*(Y0+C (z^q)*Y1)^2
 tight70:∀z∈S,0<=2097152-H.natDegree->
  (a z).natDegree+2097152<=min ((679591-(2097152-H.natDegree))/2) ((317345000-278*(2097152-H.natDegree)+210*roots52.natDegree)/1000)+roots52.natDegree+H.natDegree/\
  (c z).natDegree<=2097148+min ((679591-(2097152-H.natDegree))/2) ((317345000-278*(2097152-H.natDegree)+210*roots52.natDegree)/1000)+roots52.natDegree+H.natDegree/\
  (b z).natDegree<=min ((679591-(2097152-H.natDegree))/2) ((317345000-278*(2097152-H.natDegree)+210*roots52.natDegree)/1000)+roots52.natDegree
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
def Dependent:Prop:=
 ∃ U V R T:K[X],(U≠0\/V≠0\/R≠0\/T≠0)/\
  ∀ z∈S,f.a z*(U+C (z^q)^4*V)=f.b z*(R+C (z^q)^2*T)
def Linear:Prop:=
 ∃ U V R:K[X],R≠0/\∀ z∈S,f.a z*(U+C (z^q)^2*V)=f.b z*R
end ubr
end
section
set_option maxHeartbeats 850000
namespace ubr
section
theorem unit47 {p:K[X]} (pn:p≠0):IsUnit p↔p.natDegree=0:=by
 rw[isUnit_iff_degree_eq_zero,degree_eq_natDegree pn]
 simp
theorem uAWh (a b:K[X]) (an:a≠0\/b≠0):
 ∃ c A B:K[X],c≠0/\a=c*A/\b=c*B/\IsCoprime A B:=by
 let c:=EuclideanDomain.gcd a b
 obtain ⟨A,hA⟩:c∣a:=EuclideanDomain.gcd_dvd_left ..
 obtain ⟨B,hB⟩:c∣b:=EuclideanDomain.gcd_dvd_right ..
 have cn:c≠0:=by
  intro z
  rw[z,zero_mul] at hA hB
  exact an.elim (fun h=> h hA) (fun h=> h hB)
 refine ⟨c,A,B,cn,hA,hB,EuclideanDomain.gcdA a b,EuclideanDomain.gcdB a b,?_⟩
 apply mul_left_cancel₀ cn
 rw[mul_one]
 calc
  _=a*EuclideanDomain.gcdA a b+b*EuclideanDomain.gcdB a b:=by
   linear_combination -(EuclideanDomain.gcdA a b)*hA-(EuclideanDomain.gcdB a b)*hB
  _=c:=(EuclideanDomain.gcd_eq_gcd_ab a b).symm
theorem uAmX {S:Finset K} (M:K[X]) (mn:M≠0) (d:K->K[X])
 (hd: ∀z∈S,d z∣M)
 (few: ∀ p:K[X],¬IsUnit p->(S.filter fun z=> p∣d z).card<=3):
 ∑ z∈S,(d z).natDegree<=3*M.natDegree:=by
 by_cases u:IsUnit M
 ·have eq: ∑ z∈S,(d z).natDegree=0:=Finset.sum_eq_zero fun z hz=> by
   have n:=isUnit_of_dvd_unit (hd z hz) u
   exact (unit47 n.ne_zero).mp n
  omega
 obtain ⟨p,hp,c,mc⟩:=WfDvdMonoid.exists_irreducible_factor u mn
 have pn:=hp.ne_zero
 have cn:c≠0:=right_ne_zero_of_mul (mc ▸ mn:p*c≠0)
 have pd:0< p.natDegree:=Nat.pos_of_ne_zero (mt (unit47 pn).mpr hp.not_isUnit)
 have md:M.natDegree=p.natDegree+c.natDegree:=by rw[mc,natDegree_mul pn cn]
 have drop: ∀z∈S,∃ v:K[X],v∣c/\v∣d z/\
  (d z).natDegree=v.natDegree+(if p∣d z then p.natDegree else 0):=by
  intro z hz
  have dM:=hd z hz
  have dn:=ne_zero_of_dvd_ne_zero mn dM
  rw[mc] at dM
  by_cases h:p∣d z
  ·obtain ⟨v,hv⟩:=h
   rw[hv] at dM dn
   refine ⟨v,(mul_dvd_mul_iff_left pn).mp dM,hv ▸ dvd_mul_left _ _,?_⟩
   rw[ite_eq_left (show p∣d z from ⟨v,hv⟩),hv,natDegree_mul pn (right_ne_zero_of_mul dn)]
   omega
  ·have hcop:=(hp.coprime_iff_not_dvd.mpr h).symm
   exact ⟨d z,hcop.dvd_of_dvd_mul_left dM,dvd_refl _,by rw[ite_eq_right h,Nat.add_zero]⟩
 choose! e ed ed' he using drop
 have hh: ∀ t:K[X],¬IsUnit t->(S.filter fun z=> t∣e z).card<=3:=by
  intro t ht
  apply le_trans _ (few t ht)
  apply Finset.card_le_card
  intro z hz
  obtain ⟨hz,he'⟩:=Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz,he'.trans (ed' z hz)⟩
 have hsum:=uAmX (S:=S) c cn e ed hh
 rw[Finset.sum_congr rfl he,Finset.sum_add_distrib,<-Finset.sum_filter,Finset.sum_const,
  smul_eq_mul]
 have lim:=Nat.mul_le_mul_right p.natDegree (few p hp.not_isUnit)
 omega
termination_by M.natDegree
decreasing_by omega
theorem uA8j {S:Finset K} {M:K[X]} (mn:M≠0) (d:K->K[X])
 (hd: ∀z∈S,d z∣M)
 (few: ∀ p:K[X],¬IsUnit p->(S.filter fun z=> p∣d z).card<=3):
 S.card<=(S.filter fun z=> IsUnit (d z)).card+3*M.natDegree:=by
 have e:(S.filter fun z=> ¬IsUnit (d z)).card<=3*M.natDegree:=by
  apply le_trans _ (uAmX M mn d hd few)
  have pt (z:K) (hz:z∈S):
   (if ¬IsUnit (d z) then 1 else 0)<=(d z).natDegree:=by
   split
   ·rename_i h
    have:=mt (unit47 (ne_zero_of_dvd_ne_zero mn (hd z hz))).mpr h
    omega
   exact Nat.zero_le _
  simpa only [Finset.sum_boole,Nat.cast_id] using Finset.sum_le_sum pt
 have:=Finset.card_filter_add_card_filter_not (s:=S) (fun z=> IsUnit (d z))
 omega
end
section
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable def ax47 (x R T:K[X]):=R+x*T
noncomputable def bx47 (x U V W:K[X]):=U+x*V+x^2*W
noncomputable def rs47 (R T U V W:K[X]):=T^2*U-R*T*V+R^2*W
theorem uBFN (x R T U V W:K[X]):
 rs47 R T U V W=T^2*bx47 x U V W+ax47 x R T*((R-x*T)*W-T*V):=by
 unfold ax47 bx47 rs47
 ring
structure Pair47 (lin:Prop) (R T U V W:K[X]):Prop where
 active: ∀z∈S,ax47 (zc47 q z) R T≠0
 rel: ∀z∈S,f.a z*bx47 (zc47 q z) U V W=f.b z*ax47 (zc47 q z) R T
 low:lin->T=0/\W=0
 high: ¬lin->V=0/\rs47 R T U V W≠0
def uAWU (R T U V W:K[X]):Prop:=
 ∀d:K[X],d∣R->d∣T->d∣U->d∣V->d∣W->IsUnit d
variable {f} {R T U V W:K[X]} {lin:Prop}
theorem uAWT {R T U V W:K[X]} (s:Pair47 f lin R T U V W) (hs:4<=S.card):
 ∃ r t u v w:K[X],Pair47 f lin r t u v w/\uAWU r t u v w:=by
 by_cases ok:uAWU R T U V W
 ·exact ⟨R,T,U,V,W,s,ok⟩
 unfold uAWU at ok
 push Not at ok
 obtain ⟨d,⟨r,rfl⟩,⟨t,rfl⟩,⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩,nd⟩:=ok
 have ha (x:K[X]):ax47 x (d*r) (d*t)=d*ax47 x r t:=by unfold ax47;ring
 have hb (x:K[X]):bx47 x (d*u) (d*v) (d*w)=d*bx47 x u v w:=by unfold bx47;ring
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 have dn:d≠0:=by
  have:=s.active i hi
  rw[ha] at this
  exact left_ne_zero_of_mul this
 have sx:Pair47 f lin r t u v w:=by
  constructor
  ·intro z hz
   have:=s.active z hz
   rw[ha] at this
   exact right_ne_zero_of_mul this
  ·intro z hz
   have e:=s.rel z hz
   rw[ha,hb,mul_left_comm,mul_left_comm (f.b z)] at e
   exact mul_left_cancel₀ dn e
  ·intro h
   obtain ⟨a,b⟩:=s.low h
   exact ⟨(mul_eq_zero.mp a).resolve_left dn,(mul_eq_zero.mp b).resolve_left dn⟩
  ·intro h
   obtain ⟨a,b⟩:=s.high h
   refine ⟨(mul_eq_zero.mp a).resolve_left dn,fun z=> b ?_⟩
   calc
    _=d^3*rs47 r t u v w:=by unfold rs47;ring
    _=0:=by rw[z,mul_zero]
 have dp:0< d.natDegree:=Nat.pos_of_ne_zero (mt (unit47 dn).mpr nd)
 have lt:max r.natDegree t.natDegree < max (d*r).natDegree (d*t).natDegree:=by
  by_cases rn:r=0
  ·have nn:t≠0:=by
    intro z
    have:=sx.active i hi
    simp[ax47,rn,z] at this
   rw[rn,natDegree_zero,natDegree_mul dn nn]
   omega
  by_cases tn:t=0
  ·rw[tn,natDegree_zero,natDegree_mul dn rn]
   omega
  rw[natDegree_mul dn rn,natDegree_mul dn tn]
  omega
 exact uAWT sx hs
termination_by max R.natDegree T.natDegree
decreasing_by subst_vars;exact lt
theorem Pair47.control (s:Pair47 f lin R T U V W) (hq:q=1\/q=2) (hs:4<=S.card):
 ∃ M:K[X],M≠0/\M.natDegree<=373008+3*max R.natDegree T.natDegree/\
  ∀z∈S,∀d:K[X],d∣ax47 (zc47 q z) R T->d∣bx47 (zc47 q z) U V W->d∣M:=by
 by_cases l:lin
 ·obtain ⟨ht,_⟩:=s.low l
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
  have h:=s.active i hi
  rw[ax47,ht,mul_zero,add_zero] at h
  refine ⟨R,h,by omega,?_⟩
  intro z hz d a b
  simpa only [ax47,ht,mul_zero,add_zero] using a
 obtain ⟨v,n⟩:=s.high l
 let k:=373008+max R.natDegree T.natDegree
 have cap (z:K) (hz:z∈S):
  (ugz (zc47 q z) U V W 0).natDegree<=k:=by
  have hz0:(ax47 (zc47 q z) R T).natDegree<=max R.natDegree T.natDegree:=by
   unfold ax47
   apply (natDegree_add_le _ _).trans
   exact max_le_max le_rfl (by rw[uAnd];exact natDegree_C_mul_le _ _)
  have hp:(f.a z*bx47 (zc47 q z) U V W).natDegree<=k:=by
   rw[s.rel z hz]
   exact natDegree_mul_le.trans (Nat.add_le_add (f.bd z hz) hz0)
  rw[ugz,mul_zero,add_zero]
  change (bx47 (zc47 q z) U V W).natDegree<=k
  by_cases nn:bx47 (zc47 q z) U V W=0
  ·simp[nn]
  rw[natDegree_mul (f.an z hz) nn] at hp
  omega
 obtain ⟨bu,_,bw,_⟩:=uwj hq hs cap
 refine ⟨rs47 R T U V W,n,?_,?_⟩
 ·rw[rs47,v,mul_zero,sub_zero]
  have a1:=natDegree_mul_le (p:=T^2) (q:=U)
  have a2:=natDegree_mul_le (p:=R^2) (q:=W)
  rw[natDegree_pow] at a1 a2
  dsimp[k] at bu bw
  exact (natDegree_add_le _ _).trans (by omega)
 ·intro z hz d a b
  rw[uBFN (zc47 q z)]
  exact dvd_add (dvd_mul_of_dvd_right b _) (dvd_mul_of_dvd_left a _)
end
section
theorem u8j (a b E D:K[X]) (an:a≠0) (en:E≠0) (eq:a*D=b*E):
 ∃ n d:K[X],n≠0/\d≠0/\n*E=d*a/\n*D=d*b/\IsCoprime d n/\d∣E/\d∣D:=by
 obtain ⟨m,n,d,mn,h1,h2,cop⟩:=uAWh a E (Or.inl an)
 have dn:d≠0:=right_ne_zero_of_mul (h2 ▸ en:m*d≠0)
 have nn:n≠0:=right_ne_zero_of_mul (h1 ▸ an:m*n≠0)
 have e:n*D=d*b:=by
  apply mul_left_cancel₀ mn
  rw[<-mul_assoc,<-mul_assoc,<-h1,<-h2,eq,mul_comm]
 exact ⟨n,d,nn,dn,by rw[h1,h2];ring,e,cop.symm,by rw[h2];exact dvd_mul_left _ _,
  cop.symm.dvd_of_dvd_mul_left ⟨b,e⟩⟩
theorem uAAk {a b E D n d:K[X]} (one:IsUnit d) (e:n*E=d*a) (r:n*D=d*b):
 ∃ v:K[X],a=v*E/\b=v*D:=by
 obtain ⟨v,hv⟩:=(show d∣n from one.dvd)
 rw[hv,mul_assoc] at e r
 exact ⟨v,((one.mul_right_inj).mp e).symm,((one.mul_right_inj).mp r).symm⟩
variable {S:Finset K} {q:ℕ} {f:ubr S q}
variable {R T U V W:K[X]} {lin:Prop}
theorem Pair47.many (s:Pair47 f lin R T U V W) (hq:q=1\/q=2) (hs:100000000<=S.card)
 (prim:uAWU R T U V W):
 ∃ Xs⊆S,S.card<=Xs.card+4476096/\
  ∀z∈Xs,∃ v:K[X],f.a z=v*ax47 (zc47 q z) R T/\f.b z=v*bx47 (zc47 q z) U V W:=by
 obtain ⟨M,mn,md,mf⟩:=s.control hq (by omega)
 have vals (z:K) (hz:z∈S):=u8j _ _ _ _ (f.an z hz) (s.active z hz) (s.rel z hz)
 choose! n d nn dn left right cop da db using vals
 have div (z:K) (hz:z∈S):=mf z hz (d z) (da z hz) (db z hz)
 have few (p:K[X]) (np: ¬IsUnit p):(S.filter fun z=> p∣d z).card<=3:=by
  by_contra! h
  let B:=S.filter fun z=> p∣d z
  have e (z:K) (hz:z∈B):p∣ugz (zc47 q z) R T 0 0:=by
   obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
   simpa only [ugz,ax47,mul_zero,add_zero] using j.trans (da z i)
  have v (z:K) (hz:z∈B):p∣ugz (zc47 q z) U V W 0:=by
   obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
   simpa only [ugz,bx47,mul_zero,add_zero] using j.trans (db z i)
  have hb:4<=B.card:=h
  obtain ⟨i,j,_⟩:=u4A hq hb e
  obtain ⟨k,l,m,_⟩:=u4A hq hb v
  exact np (prim p i j k l m)
 have sm:=uAmX M mn d div few
 let k:=3*M.natDegree/99999997
 let A:=S.filter fun z=> (d z).natDegree<=k
 have hA:4<=A.card:=by
  by_contra! no
  let B:=S.filter fun z=> ¬(d z).natDegree<=k
  have size:A.card+B.card=S.card:=Finset.card_filter_add_card_filter_not ..
  have low:99999997*(k+1)<=3*M.natDegree:=calc
   _<=B.card*(k+1):=Nat.mul_le_mul_right _ (by omega)
   _=∑ _z∈B,(k+1):=by rw[Finset.sum_const,smul_eq_mul]
   _<=∑ z∈B,(d z).natDegree:=by
    apply Finset.sum_le_sum
    intro z hz
    exact Nat.lt_of_not_ge (Finset.mem_filter.mp hz).2
   _<=∑ z∈S,(d z).natDegree:=Finset.sum_le_sum_of_subset (Finset.filter_subset ..)
   _<=3*M.natDegree:=sm
  unfold k at low
  omega
 have bound (z:K) (hz:z∈A):
  (ugz (zc47 q z) R T 0 0).natDegree<=k+373008:=by
  obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
  have le:(n z*ax47 (zc47 q z) R T).natDegree<=k+373008:=by
   rw[left z i]
   exact natDegree_mul_le.trans (Nat.add_le_add j (f.ad z i))
  rw[natDegree_mul (nn z i) (s.active z i)] at le
  simp only[ugz,mul_zero,add_zero]
  unfold ax47 at le
  omega
 obtain ⟨r,t,_⟩:=uwj hq hA bound
 have cost:3*M.natDegree<=4476096:=by unfold k at r t;omega
 refine ⟨_,Finset.filter_subset (fun z=> IsUnit (d z)) S,
  (uA8j mn d div few).trans (Nat.add_le_add_left cost _),?_⟩
 intro z hz
 obtain ⟨i,j⟩:=Finset.mem_filter.mp hz
 exact uAAk j (left z i) (right z i)
end
section
theorem uBjx {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:4<=S.card)
 {M a b c d:K[X]} (f: ∀z∈S,M∣ugz (zc47 q z) a b c d) (x:K[X]):
 M∣ugz x a b c d:=by
 obtain ⟨i,j,k,l⟩:=u4A hq hs f
 exact dvd_add (dvd_add (dvd_add i (dvd_mul_of_dvd_right j _)) (dvd_mul_of_dvd_right k _))
  (dvd_mul_of_dvd_right l _)
theorem uBkg (q:ℕ) (z:K) {a b c d:K[X]} {n:ℕ}
 (ad:a.natDegree<=n) (bd:b.natDegree<=n) (cd:c.natDegree<=n) (dd:d.natDegree<=n):
 (ugz (zc47 q z) a b c d).natDegree<=n:=by
 have cz:=upZ q z
 have z1:=natDegree_mul_le (p:=zc47 q z) (q:=b)
 have z2:=natDegree_mul_le (p:=zc47 q z^2) (q:=c)
 have z3:=natDegree_mul_le (p:=zc47 q z^3) (q:=d)
 rw[natDegree_pow] at z2 z3
 exact (natDegree_add_le _ _).trans (max_le
  ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ad (by omega)))
   (by omega))) (by omega))
theorem uD0u {H zz:K[X]} (hd:1984591<=H.natDegree)
 (zd:zz.natDegree<=3962188+H.natDegree) (h:H^3∣zz):zz=0:=by
 by_contra n
 have:=natDegree_le_of_dvd h n
 rw[natDegree_pow] at this
 omega
theorem uCSj (x a b c d g p r u v:K[X]):
 ugz x a b c d+g*ugz x p r u v=
 ugz x (a+g*p) (b+g*r) (c+g*u) (d+g*v):=by
 unfold ugz
 ring
theorem uAsm (x a b c d g:K[X]):
 ugz x (g*a) (g*b) (g*c) (g*d)=g*ugz x a b c d:=by
 unfold ugz
 ring
theorem cog47 {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:4<=S.card)
 {H g a b c d p r u v:K[X]}
 (e: ∀z∈S,H^3∣ugz (zc47 q z) a b c d+g*ugz (zc47 q z) p r u v)
 (x:K[X]):H^3∣ugz x a b c d+g*ugz x p r u v:=by
 simp only[uCSj] at e ⊢
 exact uBjx hq hs e x
def u9t (H p r u v g a b c d:K[X]):Prop:=
 g≠0/\g.natDegree<=1492032/\
 a.natDegree<=3589180+H.natDegree/\b.natDegree<=3589180+H.natDegree/\c.natDegree<=3589180+H.natDegree/\d.natDegree<=3589180+H.natDegree/\
 ∀ x:K[X],H^3∣ugz x a b c d+g*ugz x p r u v
variable {S:Finset K} {q:ℕ} {f:ubr S q} {J:Finset K} {h:K-> K[X]} {p r u v:K[X]}
theorem uCXi (hq:q=1\/q=2) (s:J⊆S) (hs:4<=J.card)
 (hn: ∀ z∈J,h z≠0) (hd: ∀ z∈J,(h z).natDegree<=373008)
 (fit: ∀ z∈J,f.H^3∣f.c z+h z*ugz (zc47 q z) p r u v):
 ∃ g a b c d:K[X],u9t f.H p r u v g a b c d:=by
 obtain ⟨L,lj,lc⟩:=Finset.exists_subset_card_eq hs
 let g:=∏ z∈L,h z
 let j:=fun z:K=> ∏ y∈L.erase z,h y
 have pd (U:Finset K) (sub:U⊆J):(∏ i∈U,h i).natDegree<=U.card*373008:=by
  apply (natDegree_prod_le U h).trans
  have d:=Finset.sum_le_sum (s:=U) (f:=fun i=> (h i).natDegree) (g:=fun _=> 373008)
   (fun z hz=> hd z (sub hz))
  rw[Finset.sum_const,smul_eq_mul] at d
  exact d
 obtain ⟨a,b,c,d,T,tl,tc,sol⟩:=uBjw hq (le_of_eq lc.symm) (fun z=> j z*f.c z)
 have bound (z:K) (hz:z∈T):(ugz (zc47 q z) a b c d).natDegree<=3589180+f.H.natDegree:=by
  rw[sol z hz]
  have jd:=pd (L.erase z) ((Finset.erase_subset z L).trans lj)
  rw[Finset.card_erase_of_mem (tl hz),lc] at jd
  exact (natDegree_mul_le.trans (Nat.add_le_add jd (f.cf z (s (lj (tl hz)))))).trans (by omega)
 obtain ⟨ad,bd,cd,dd⟩:=uwj hq tc bound
 refine ⟨g,a,b,c,d,Finset.prod_ne_zero_iff.mpr (fun z hz=> hn z (lj hz)),
  ?_,ad,bd,cd,dd,?_⟩
 ·have:=pd L lj
  rw[lc] at this
  exact this
 apply cog47 hq tc
 intro z hz
 have gg:g=j z*h z:=(Finset.prod_erase_mul L h (tl hz)).symm
 rw[sol z hz,gg,mul_assoc,<-mul_add]
 exact dvd_mul_of_dvd_right (fit z (lj (tl hz))) _
theorem u0o {g a:K[X]} {n:ℕ} (gn:g≠0) (h:(g*a).natDegree<=n):
 a.natDegree<=n:=by
 by_cases an:a=0
 ·simp[an]
 rw[natDegree_mul gn an] at h
 omega
theorem u9t.identity {g a b c d:K[X]} (t:u9t f.H p r u v g a b c d)
 {z:K} (hz:z∈S) {h:K[X]} (hd:h.natDegree<=373008)
 (fit:f.H^3∣f.c z+h*ugz (zc47 q z) p r u v):
 g*f.c z=h*ugz (zc47 q z) a b c d:=by
 obtain ⟨_,gd,ad,bd,cd,dd,et⟩:=t
 apply sub_eq_zero.mp
 apply uD0u f.hd
 ·exact (natDegree_sub_le _ _).trans (max_le
   ((natDegree_mul_le.trans (Nat.add_le_add gd (f.cf z hz))).trans (by omega))
   ((natDegree_mul_le.trans (Nat.add_le_add hd (uBkg q z ad bd cd dd))).trans (by omega)))
 convert dvd_sub (dvd_mul_of_dvd_right fit g) (dvd_mul_of_dvd_right (et (zc47 q z)) h) using 1
 ring
end
section
variable {S:Finset K} {q:ℕ} {f:ubr S q} {J:Finset K} {h:K-> K[X]} {p r u v:K[X]}
theorem uCBQ (hq:q=1\/q=2) (s:J⊆S) (hs:4<=J.card)
 (hn: ∀ z∈J,h z≠0) (hd: ∀ z∈J,(h z).natDegree<=373008)
 (fit: ∀ z∈J,f.H^3∣f.c z+h z*ugz (zc47 q z) p r u v):
 ∃ g a b c d:K[X],u9t f.H p r u v g a b c d/\
  ∃ L⊆J,J.card<=L.card+4476096/\∀ z∈L,∃ w:K[X],
   h z=w*g/\f.c z=w*ugz (zc47 q z) a b c d:=by
 obtain ⟨g₀,a₀,b₀,c₀,d₀,t₀⟩:=uCXi hq s hs hn hd fit
 let P:=fun k:ℕ=> ∃g a b c d:K[X],u9t f.H p r u v g a b c d/\g.natDegree=k
 have ex: ∃k,P k:=⟨_,_,_,_,_,_,t₀,rfl⟩
 obtain ⟨g,a,b,c,d,tk,gd⟩:=Nat.find_spec ex
 have gn:=tk.1
 have rc (z:K) (hz:z∈J):=uAWh (h z) g (Or.inr gn)
 choose! l n m ln lh lg co using rc
 have div (z:K) (hz:z∈J):m z∣g:=by rw[lg z hz];exact dvd_mul_left _ _
 have iden (z:K) (hz:z∈J):
  m z*f.c z=n z*ugz (zc47 q z) a b c d:=by
  have e:=u9t.identity tk (s hz) (hd z hz) (fit z hz)
  rw[lg z hz,lh z hz,mul_assoc,mul_assoc] at e
  exact mul_left_cancel₀ (ln z hz) e
 have few (e:K[X]) (no: ¬IsUnit e):(J.filter fun z=> e∣m z).card<=3:=by
  by_contra! hsz
  let B:=J.filter fun z=> e∣m z
  have cb:4<=B.card:=hsz
  obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< B.card)
  obtain ⟨i,j⟩:=Finset.mem_filter.mp hy
  obtain ⟨G,eq⟩:=j.trans (div y i)
  have en:e≠0:=left_ne_zero_of_mul (eq ▸ gn:e*G≠0)
  have nn:G≠0:=right_ne_zero_of_mul (eq ▸ gn:e*G≠0)
  have hc (z:K) (hz:z∈B):e∣ugz (zc47 q z) a b c d:=by
   obtain ⟨hz,zv⟩:=Finset.mem_filter.mp hz
   exact zv.trans ((co z hz).symm.dvd_of_dvd_mul_left ⟨f.c z,(iden z hz).symm⟩)
  obtain ⟨⟨a',ha⟩,⟨b',hb⟩,⟨c',hc'⟩,⟨d',hd'⟩⟩:=u4A hq cb hc
  have mini:P G.natDegree:=by
   obtain ⟨_,gm,am,bm,cm,dm,tk'⟩:=tk
   rw[eq] at gm;rw[ha] at am;rw[hb] at bm;rw[hc'] at cm;rw[hd'] at dm
   refine ⟨G,a',b',c',d',⟨nn,u0o en gm,u0o en am,u0o en bm,
    u0o en cm,u0o en dm,?_⟩,rfl⟩
   apply cog47 hq cb
   intro z hz
   obtain ⟨hz,zv⟩:=Finset.mem_filter.mp hz
   obtain ⟨m',hh⟩:=zv
   have rel:=iden z hz
   rw[ha,hb,hc',hd',uAsm,hh,mul_assoc,mul_left_comm (n z)] at rel
   have rel':=mul_left_cancel₀ en rel
   have g':G=l z*m':=by
    apply mul_left_cancel₀ en
    rw[<-eq,lg z hz,hh,mul_left_comm]
   have h':(n z)*(ugz (zc47 q z) a' b' c' d'+G*ugz (zc47 q z) p r u v)=
    m'*(f.c z+h z*ugz (zc47 q z) p r u v):=by
    rw[mul_add,<-rel',g',lh z hz]
    ring
   have f1:=dvd_mul_of_dvd_right (fit z hz) m'
   rw[<-h'] at f1
   have f2:=tk' (zc47 q z)
   rw[eq,ha,hb,hc',hd',uAsm,mul_assoc,<-mul_add] at f2
   obtain ⟨i',j',cj⟩:=co z hz
   rw[hh] at cj
   have cp:IsCoprime (n z) e:=⟨i',j'*m',by rw[<-cj];ring⟩
   obtain ⟨α,β,o⟩:=cp
   convert dvd_add (dvd_mul_of_dvd_right f1 α) (dvd_mul_of_dvd_right f2 β) using 1
   linear_combination -(ugz (zc47 q z) a' b' c' d'+G*ugz (zc47 q z) p r u v)*o
  have hl:=Nat.find_min' ex mini
  have ed:0< e.natDegree:=Nat.pos_of_ne_zero (mt (unit47 en).mpr no)
  rw[eq,natDegree_mul en nn] at gd
  omega
 have nb:=uA8j gn m div few
 have cap:=tk.2.1
 refine ⟨g,a,b,c,d,tk,_,Finset.filter_subset (fun z=> IsUnit (m z)) J,by omega,?_⟩
 intro z hz
 obtain ⟨hz,hu⟩:=Finset.mem_filter.mp hz
 exact uAAk hu (by rw[lh z hz,lg z hz];ring:n z*g=m z*h z) (iden z hz).symm
end
section
variable {S:Finset K} {q:ℕ} (f:ubr S q)
structure Pack47 (lin:Prop) where
 R:K[X]
 T:K[X]
 U:K[X]
 V:K[X]
 W:K[X]
 c₀:K[X]
 c₁:K[X]
 c₂:K[X]
 c₃:K[X]
 I₀:Finset K
 sub:I₀⊆S
 card:S.card<=I₀.card+8952192
 low:lin->T=0/\W=0
 high: ¬lin->V=0/\rs47 R T U V W≠0
 active: ∀z∈I₀,ax47 (zc47 q z) R T≠0
 factor: ∀z∈I₀,∃h:K[X],f.a z=h*ax47 (zc47 q z) R T/\f.b z=h*bx47 (zc47 q z) U V W/\
  f.c z=h*ugz (zc47 q z) c₀ c₁ c₂ c₃
 contact: ∀ z:K,f.H^3∣ugz (zc47 q z) c₀ c₁ c₂ c₃+
  ax47 (zc47 q z) R T*(f.Y0+C (z^q)*f.Y1)^4+
  f.H*bx47 (zc47 q z) U V W*(f.Y0+C (z^q)*f.Y1)^2
 rd:R.natDegree<=373008
 td:T.natDegree<=373008
 ud:U.natDegree<=373008
 vd:V.natDegree<=373008
 wd:W.natDegree<=373008
 c0d:c₀.natDegree<=4567308
 c1d:c₁.natDegree<=4567308
 c2d:c₂.natDegree<=4567308
 c3d:c₃.natDegree<=4567308
 c0f:c₀.natDegree<=2470156+f.H.natDegree
 c1f:c₁.natDegree<=2470156+f.H.natDegree
 c2f:c₂.natDegree<=2470156+f.H.natDegree
 c3f:c₃.natDegree<=2470156+f.H.natDegree
theorem uAe1 (x Y₀ Y₁ H R T U V W:K[X]):
 ax47 (x^2) R T*(Y₀+x*Y₁)^4+H*bx47 (x^2) U V W*(Y₀+x*Y₁)^2=
 ugz (x^2) (R*Y₀^4+H*U*Y₀^2) (T*Y₀^4+H*(U*Y₁^2+V*Y₀^2))
  (R*Y₁^4+H*(V*Y₁^2+W*Y₀^2)) (T*Y₁^4+H*W*Y₁^2):=by
 rw[show (Y₀+x*Y₁)^4=((Y₀+x*Y₁)^2)^2 by ring,add_pow_char _ _ 2,add_pow_char _ _ 2]
 unfold ax47 bx47 ugz
 ring
variable {f} {R T U V W:K[X]} {lin:Prop}
theorem Pair47.pack (s:Pair47 f lin R T U V W) (hq:q=1\/q=2) (hs:100000000<=S.card):
 Nonempty (Pack47 f lin):=by
 obtain ⟨r,t,u,v,w,l,pr⟩:=uAWT s (by omega)
 obtain ⟨J,sub,sz,hh⟩:=l.many hq hs pr
 choose! h ha hb using hh
 have hn (z:K) (hz:z∈J):h z≠0:=by
  have e:=f.an z (sub hz)
  rw[ha z hz] at e
  exact left_ne_zero_of_mul e
 have hd (z:K) (hz:z∈J):(h z).natDegree<=373008:=by
  have e:=f.ad z (sub hz)
  rw[ha z hz,mul_comm (h z)] at e
  exact u0o (l.active z (sub hz)) e
 have fit (z:K) (hz:z∈J):
  f.H^3∣f.c z+h z*ugz (zc47 q z)
   (r*f.Y0^4+f.H*u*f.Y0^2) (t*f.Y0^4+f.H*(u*f.Y1^2+v*f.Y0^2))
   (r*f.Y1^4+f.H*(v*f.Y1^2+w*f.Y0^2)) (t*f.Y1^4+f.H*w*f.Y1^2):=by
  unfold zc47
  rw[<-uAe1]
  have e:=f.fit z (sub hz)
  rw[ha z hz,hb z hz] at e
  unfold zc47 at e
  convert e using 1
  ring
 obtain ⟨g,a,b,c,d,tk,L,lj,ln,cp⟩:=uCBQ hq sub (by omega) hn hd fit
 have gn:=tk.1
 have hs':4<=L.card:=by omega
 have factor: ∀z∈L,∃j:K[X],f.a z=j*ax47 (zc47 q z) (g*r) (g*t)/\
  f.b z=j*bx47 (zc47 q z) (g*u) (g*v) (g*w)/\f.c z=j*ugz (zc47 q z) a b c d:=by
  intro z hz
  obtain ⟨i,hi,ci⟩:=cp z hz
  refine ⟨i,?_,?_,ci⟩
  ·rw[ha z (lj hz),hi];unfold ax47;ring
  ·rw[hb z (lj hz),hi];unfold bx47;ring
 have dn (z:K) (hz:z∈L):
  (ugz (zc47 q z) (g*r) (g*t) 0 0).natDegree<=373008/\
  (ugz (zc47 q z) (g*u) (g*v) (g*w) 0).natDegree<=373008/\
  (ugz (zc47 q z) a b c d).natDegree<=4567308/\
  (ugz (zc47 q z) a b c d).natDegree<=2470156+f.H.natDegree:=by
  obtain ⟨i,x,y,z'⟩:=factor z hz
  have m:=sub (lj hz)
  have ihn:=f.an z m
  have ia:=f.ad z m
  have ib:=f.bd z m
  have ic:=f.cd z m
  have icf:=f.cf z m
  rw[x] at ihn ia
  rw[y] at ib
  rw[z'] at ic icf
  have nn:=left_ne_zero_of_mul ihn
  refine ⟨?_,?_,u0o nn ic,u0o nn icf⟩
  ·simpa only [ugz,ax47,mul_zero,add_zero] using u0o nn ia
  ·simpa only [ugz,bx47,mul_zero,add_zero] using u0o nn ib
 obtain ⟨ra,ta,_⟩:=uwj hq hs' (fun z hz=> (dn z hz).1)
 obtain ⟨ua,va,wa,_⟩:=uwj hq hs' (fun z hz=> (dn z hz).2.1)
 obtain ⟨ad,bd,cd,dd⟩:=uwj hq hs' (fun z hz=> (dn z hz).2.2.1)
 obtain ⟨af,bf,cf,df⟩:=uwj hq hs' (fun z hz=> (dn z hz).2.2.2)
 refine ⟨g*r,g*t,g*u,g*v,g*w,a,b,c,d,L,lj.trans sub,by omega,?_,?_,?_,factor,?_,
  ra,ta,ua,va,wa,ad,bd,cd,dd,af,bf,cf,df⟩
 ·intro j;obtain ⟨e₁,e₂⟩:=l.low j
  rw[e₁,e₂,mul_zero];exact ⟨rfl,rfl⟩
 ·intro j;obtain ⟨e₁,e₂⟩:=l.high j
  refine ⟨by rw[e₁,mul_zero],?_⟩
  have eq:rs47 (g*r) (g*t) (g*u) (g*v) (g*w)=g^3*rs47 r t u v w:=by unfold rs47;ring
  rw[eq];exact mul_ne_zero (pow_ne_zero _ gn) e₂
 ·intro z hz
  obtain ⟨j,e,_⟩:=factor z hz
  have n:=f.an z (sub (lj hz))
  rw[e] at n
  exact right_ne_zero_of_mul n
 ·intro z
  have m:=tk.2.2.2.2.2.2 (C (z^q)^2)
  rw[<-uAe1] at m
  unfold zc47
  convert m using 1
  unfold ax47 bx47
  ring
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
section
noncomputable def row (z:K):Fin 4->K[X]:=
 ![f.a z,C (z^q)^4*f.a z,f.b z,C (z^q)^2*f.b z]
private theorem update_eq (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4->K[X]):
 (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem update_row (no: ¬f.Dependent) (A:Matrix (Fin 4) (Fin 4) K[X])
 (an:A.det≠0) (i:Fin 4): ∃ z∈S,(A.updateRow i (f.row z)).det≠0:=by
 let L:=A.transpose.adjugate i
 have hn:L 0≠0\/L 1≠0\/L 2≠0\/L 3≠0:=by
  by_contra! h
  apply an
  have e:=update_eq A i (A i)
  rw[Matrix.updateRow_eq_self] at e
  rw[e]
  change L ⬝ᵥ A i=0
  simp[dotProduct,Fin.sum_univ_four,h]
 by_contra! h
 apply no
 refine ⟨L 0,L 1,L 2,L 3,hn,?_⟩
 intro z hz
 have e:=h z hz
 rw[update_eq] at e
 change L ⬝ᵥ f.row z=0 at e
 simp[dotProduct,Fin.sum_univ_four,row,-map_pow] at e
 linear_combination e-f.b z*(L 2+C (z^q)^2*L 3)*CharTwo.two_eq_zero (R:=K[X])
theorem uABw (no: ¬f.Dependent):
 ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0/\∀ i,∃ z∈S,A i=f.row z:=by
 have get (m:ℕ) (hm:m<=4):
  ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0/\
   ∀ i:Fin 4,i.val< m->∃ z∈S,A i=f.row z:=by
  induction m with
  | zero=> exact ⟨1,by rw[Matrix.det_one];exact one_ne_zero,fun i hi=> by omega⟩
  | succ m ih=>
   obtain ⟨A,an,old⟩:=ih (by omega)
   let j:Fin 4:=⟨m,hm⟩
   obtain ⟨z,hz,n⟩:=f.update_row no A an j
   refine ⟨_,n,?_⟩
   intro i hi
   by_cases h:i=j
   ·subst i
    exact ⟨z,hz,Matrix.updateRow_self⟩
   ·have lt:i.val< m:=by
     have:i.val≠m:=fun e=> h (Fin.ext e)
     omega
    obtain ⟨y,hy,e⟩:=old i lt
    exact ⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
 obtain ⟨A,n,e⟩:=get 4 le_rfl
 exact ⟨A,n,fun i=> e i i.isLt⟩
end
section
theorem det_degree (A:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4->ℕ)
 (bounds: ∀ i j,(A i j).natDegree<=k j):
 A.det.natDegree<=∑ j,k j:=by
 rw[Matrix.det_apply']
 apply natDegree_sum_le_of_forall_le
 intro σ _
 refine natDegree_mul_le.trans ?_
 have h:((↑(↑(Equiv.Perm.sign σ):ℤ)):K[X]).natDegree=0:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h<;>simp[h]
 rw[h,zero_add]
 exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _=> bounds (σ i) i)
theorem uAsg (h:ℕ) (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4->K[X])
 (bounds: ∀ i j,(A i j).natDegree<=373008)
 (rhs: ∀ i,(B i).natDegree<=2470156+h):
 A.det.natDegree<=1492032/\∀ j,(A.cramer B j).natDegree<=3589180+h:=by
 constructor
 ·exact (det_degree A (fun _=> 373008) bounds).trans (by decide)
 intro j
 rw[Matrix.cramer_apply]
 apply (det_degree _ (fun i=> if i=j then 2470156+h else 373008) ?_).trans
 ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
 intro i l
 by_cases e:l=j
 ·subst l
  rw[ite_eq_left rfl,Matrix.updateCol_self]
  exact rhs i
 rw[ite_eq_right e,Matrix.updateCol_ne e]
 exact bounds i l
theorem row_degree (z:K) (hz:z∈S) (i:Fin 4):
 (f.row z i).natDegree<=373008:=by
 have aux (n:ℕ) {p:K[X]} (d:p.natDegree<=373008):
  (C (z^q)^n*p).natDegree<=373008:=by
  apply natDegree_mul_le.trans
  rw[<-map_pow,natDegree_C,zero_add]
  exact d
 fin_cases i
 ·exact f.ad z hz
 ·exact aux 4 (f.ad z hz)
 ·exact f.bd z hz
 ·exact aux 2 (f.bd z hz)
noncomputable def target:Fin 4->K[X]:=![f.Y0^4,f.Y1^4,f.H*f.Y0^2,f.H*f.Y1^2]
theorem row_fit (z:K) (hz:z∈S):
 f.H^3∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit z hz
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
theorem uDJU (z:K) (hz:z∈S):
 f.H^3*f.roots52^2∣f.c z+f.row z ⬝ᵥ f.target:=by
 have e:=f.fit67 z hz
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2] at e
 convert e using 1
 simp[row,target,dotProduct,Fin.sum_univ_four]
 ring
theorem cramer_fit (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4->K[X])
 (h: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target):
 ∀ j,f.H^3∣A.cramer B j+A.det*f.target j:=by
 have h':A.cramer B+A.det • f.target=A.adjugate *ᵥ (B+A *ᵥ f.target):=by
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.mulVec_add,Matrix.mulVec_mulVec,
   Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 intro j
 change f.H^3∣(A.cramer B+A.det • f.target) j
 rw[h']
 change f.H^3∣∑ i,A.adjugate j i*(B i+A i ⬝ᵥ f.target)
 apply Finset.dvd_sum
 intro i _
 exact dvd_mul_of_dvd_right (h i) _
end
section
noncomputable def recv:Fin 2->K[X]:=![f.Y0,f.Y1]
structure udK where
 D:K[X]
 dn:D≠0
 dd:D.natDegree<=1492032
 U:Fin 2->K[X]
 V:Fin 2->K[X]
 u:Fin 2->K[X]
 v:Fin 2->K[X]
 ud: ∀ i,(U i).natDegree<=3589180
 vd: ∀ i,(V i).natDegree<=5686332
 sharpU: ∀ i,(U i).natDegree+4194304<=3589180+2*f.H.natDegree
 sharpV: ∀ i,(V i).natDegree<=3589180+f.H.natDegree
 ui: ∀ i,U i=D*(f.recv i)^2+f.H^2*u i
 vi: ∀ i,V i=D*(f.recv i)^4+f.H^3*v i
private theorem v_aux (p D y:K[X]) (h:f.H^3∣p+D*y^4):
 ∃ v,p=D*y^4+f.H^3*v:=by
 obtain ⟨v,e⟩:=h
 exact ⟨v,by rw[<-e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]⟩
private theorem u_aux (p D y:K[X]) (h:f.H^3∣p+D*(f.H*y^2))
 (d:p.natDegree+4194304<=3589180+3*f.H.natDegree):
 ∃ U u,U=D*y^2+f.H^2*u/\U.natDegree+4194304<=3589180+2*f.H.natDegree/\
  f.H*U=p/\p+D*(f.H*y^2)=f.H^3*u:=by
 obtain ⟨u,e⟩:=h
 let U:=D*y^2+f.H^2*u
 have E:f.H*U=p:=by
  unfold U
  linear_combination -e+D*f.H*y^2*CharTwo.two_eq_zero (R:=K[X])
 refine ⟨U,u,rfl,?_,E,e⟩
 have b:=f.hd
 by_cases n:U=0
 ·rw[n,natDegree_zero];omega
 rw[<-E,natDegree_mul f.hn n] at d
 omega
private theorem uAse (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (hz:∀ i,z i∈S)
 (e:∀ i,A i=f.row (z i)) (B:Fin 4->K[X]) (fit:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target)
 (j:Fin 4) (hi:j=2\/j=3) (u:K[X]) (eq:A.cramer B j+A.det*f.target j=f.H^3*u):
 f.roots52^6∣u:=by
 let C0:=B+A *ᵥ f.target
 have cp:A.cramer C0=A.cramer B+A.det • f.target:=by
  unfold C0
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
   Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 have dv:f.H^3*f.roots52^6∣A.cramer C0 j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have rhs (i:Fin 4):f.H^3*f.roots52^2∣C0 i:=fit i
  rcases hi with rfl|rfl
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠2),
    Matrix.updateCol_ne (by decide:(1:Fin 4)≠2),Matrix.updateCol_self,
    Matrix.updateCol_ne (by decide:(3:Fin 4)≠2),
    show f.H^3*f.roots52^6=f.roots52*f.roots52*(f.H^3*f.roots52^2)*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (rhs _)) (d3 _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠3),
    Matrix.updateCol_ne (by decide:(1:Fin 4)≠3),
    Matrix.updateCol_ne (by decide:(2:Fin 4)≠3),Matrix.updateCol_self,
    show f.H^3*f.roots52^6=f.roots52*f.roots52*f.roots52^2*(f.H^3*f.roots52^2) by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (d2 _)) (rhs _)
 rw[cp] at dv
 change f.H^3*f.roots52^6∣A.cramer B j+A.det*f.target j at dv
 rw[eq] at dv
 obtain ⟨q,hq⟩:=dv
 rw[mul_assoc] at hq
 exact ⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private theorem uAsf (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (hz:∀ i,z i∈S)
 (e:∀ i,A i=f.row (z i)) (B:Fin 4->K[X]) (fit:∀i,f.H^3∣B i+A i ⬝ᵥ f.target)
 (j:Fin 4) (hi:j=0\/j=1) (u:K[X]) (eq:A.cramer B j+A.det*f.target j=f.H^3*u):
 f.roots52^5∣u:=by
 let C0:=B+A *ᵥ f.target
 have cp:A.cramer C0=A.cramer B+A.det • f.target:=by
  unfold C0
  rw[Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_eq_adjugate_mulVec,
   Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec]
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 have dv:f.H^3*f.roots52^5∣A.cramer C0 j:=by
  rw[Matrix.cramer_apply,Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four]
  have rhs (i:Fin 4):f.H^3∣C0 i:=fit i
  rcases hi with rfl|rfl
  ·rw[Matrix.updateCol_self,Matrix.updateCol_ne (by decide:(1:Fin 4)≠0),
    Matrix.updateCol_ne (by decide:(2:Fin 4)≠0),Matrix.updateCol_ne (by decide:(3:Fin 4)≠0),
    show f.H^3*f.roots52^5=f.H^3*f.roots52*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (rhs _) (d1 _)) (d2 _)) (d3 _)
  ·rw[Matrix.updateCol_ne (by decide:(0:Fin 4)≠1),Matrix.updateCol_self,
    Matrix.updateCol_ne (by decide:(2:Fin 4)≠1),Matrix.updateCol_ne (by decide:(3:Fin 4)≠1),
    show f.H^3*f.roots52^5=f.roots52*f.H^3*f.roots52^2*f.roots52^2 by ring]
   exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (rhs _)) (d2 _)) (d3 _)
 rw[cp] at dv
 change f.H^3*f.roots52^5∣A.cramer B j+A.det*f.target j at dv
 rw[eq] at dv
 obtain ⟨q,hq⟩:=dv
 rw[mul_assoc] at hq
 exact ⟨q,mul_left_cancel₀ (pow_ne_zero 3 f.hn) hq⟩
private theorem uBlP (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (hz:∀ i,z i∈S)
 (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree<=373008)
 (col:∀ i j,j=0\/j=1->(A i j).natDegree<=f.H.natDegree-1724144) :
 f.roots52^6∣A.det:=by
 have d0 (i:Fin 4):f.roots52∣A i 0:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).1
 have d1 (i:Fin 4):f.roots52∣A i 1:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).1 (C ((z i)^q)^4)
 have d2 (i:Fin 4):f.roots52^2∣A i 2:=by
  rw[e i]
  exact (f.rootRows52 _ (hz i)).2.1
 have d3 (i:Fin 4):f.roots52^2∣A i 3:=by
  rw[e i]
  exact dvd_mul_of_dvd_right (f.rootRows52 _ (hz i)).2.1 (C ((z i)^q)^2)
 rw[Matrix.det_apply',show f.roots52^6=f.roots52*f.roots52*f.roots52^2*f.roots52^2 by ring]
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[Fin.prod_univ_four]
 exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d0 _) (d1 _)) (d2 _)) (d3 _)
private theorem uAtJ (A:Matrix (Fin 4) (Fin 4) K[X]) (r s:ℕ)
 (bd:∀ i j,(A i j).natDegree<=s)
 (col:∀ i j,j=0\/j=1->(A i j).natDegree<=r) :
 A.det.natDegree<=r+r+s+s:=by
 have w:∀ i j,(A i j).natDegree<=(![r,r,s,s]:Fin 4->ℕ) j:=by
  intro i j
  fin_cases j
  ·exact col _ _ (.inl rfl)
  ·exact col _ _ (.inr rfl)
  ·exact bd _ _
  ·exact bd _ _
 have h:=det_degree A _ w
 simpa [Fin.sum_univ_four] using h
private theorem uBlS (A:Matrix (Fin 4) (Fin 4) K[X])
 (bd:∀ i j,(A i j).natDegree<=373008)
 (col:∀ i j,j=0\/j=1->(A i j).natDegree<=f.H.natDegree-1724144) :
 A.det.natDegree+4194304<=1492032+2*f.H.natDegree:=by
 have b:=uAtJ A _ _ bd col
 have hd:=f.hd
 omega
private theorem uBlR (A:Matrix (Fin 4) (Fin 4) K[X]) (z:Fin 4->K) (hz:∀ i,z i∈S)
 (e:∀ i,A i=f.row (z i)) (bd:∀ i j,(A i j).natDegree<=373008)
 (col:∀ i j,j=0\/j=1->(A i j).natDegree<=f.H.natDegree-1724144) :
 A.det.natDegree+4194304<=4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree:=by
 have w:∀ i j,(A i j).natDegree<=(min 326290 (317345+21*f.roots52.natDegree/100))+f.roots52.natDegree:=by
  intro i j
  obtain ⟨_,_,a,b⟩:=f.rootRows52 _ (hz i)
  rw[e i]
  fin_cases j
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact b)
 have c (i j:Fin 4) (u:j=0\/j=1):(A i j).natDegree<=
  (min 326290 (317345+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree-2097152:=by
  have da:=(f.support53 _ (hz i))
  rw[e i]
  rcases u with rfl|rfl
  ·change (f.a (z i)).natDegree<=_;omega
  change (C ((z i)^q)^4*f.a (z i)).natDegree<=_
  apply natDegree_mul_le.trans
  rw[<-map_pow,natDegree_C,zero_add]
  omega
 have b:=uAtJ A _ _ w c
 have:=f.hd
 omega
structure udK.Initial52 {S:Finset K} {q:ℕ} {f:ubr S q} (s:f.udK):Prop where
 triple52:f.roots52^6∣s.D
 narrow52:s.D.natDegree+4194304<=1492032+2*f.H.natDegree
 local52:s.D.natDegree+4194304<=4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree
 vroot64:∀i,f.roots52^5∣s.v i
 uroot53:∀i,f.roots52^6∣s.u i
 udeg53:∀i,(s.U i).natDegree+4194304<=2097148+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree
 vdeg60:∀i,(s.V i).natDegree<=2097148+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+f.H.natDegree
theorem span47 (no: ¬f.Dependent):∃s:f.udK,s.Initial52:=by
 obtain ⟨A,an,rows⟩:=f.uABw no
 choose z hz e using rows
 let B:Fin 4->K[X]:=fun i=> f.c (z i)
 have bd: ∀ i j,(A i j).natDegree<=373008:=by
  intro i j
  rw[e i]
  exact f.row_degree _ (hz i) _
 have fit: ∀ i,f.H^3∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.row_fit _ (hz i)
 have full67:∀i,f.H^3*f.roots52^2∣B i+A i ⬝ᵥ f.target:=by
  intro i
  rw[e i]
  exact f.uDJU _ (hz i)
 have col (i j:Fin 4) (low:j=0\/j=1):
  (A i j).natDegree<=f.H.natDegree-1724144:=by
  have lim:=f.support (z i) (hz i)
  rw[e i]
  rcases low with rfl|rfl
  ·change (f.a (z i)).natDegree<=_
   omega
  ·change (C ((z i)^q)^4*f.a (z i)).natDegree<=_
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
   omega
 have uc (j:Fin 4) (hi:j=2\/j=3):
  (A.cramer B j).natDegree+4194304<=3589180+3*f.H.natDegree:=by
  let load:Fin 4->ℕ:=fun l=> if l=j then 2470156+f.H.natDegree
   else if l=0\/l=1 then f.H.natDegree-1724144 else 373008
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree<=load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq]
   dsimp only[load]
   rw[ite_eq_right eq]
   split
   ·exact col _ _ (by assumption)
   ·exact bd _ _
  rw[Matrix.cramer_apply]
  have v:=det_degree _ load db
  have hd:=f.hd
  rcases hi with rfl|rfl<;>simp[load,Fin.sum_univ_four] at v<;>omega
 have uc53 (j:Fin 4) (hi:j=2\/j=3) (U:K[X]) (eq:f.H*U=A.cramer B j):
  U.natDegree+4194304<=2097148+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+2*f.H.natDegree:=by
  let m:=(min 326290 (317345+21*f.roots52.natDegree/100))+f.roots52.natDegree
  let load:Fin 4->ℕ:=fun l=> if l=j then 2097148+(min 326290 (317345+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree
   else if l=0\/l=1 then f.H.natDegree+m-2097152 else m
  have db (i l:Fin 4):((A.updateCol j B) i l).natDegree<=load l:=by
   by_cases eq:l=j
   ·subst l
    rw[Matrix.updateCol_self]
    exact (f.cf60 _ (hz i)).trans (by simp[load])
   rw[Matrix.updateCol_ne eq,e i]
   have da:(f.a (z i)).natDegree<=f.H.natDegree+m-2097152:=by
    have:=f.support53 _ (hz i)
    unfold m
    omega
   have db':(f.b (z i)).natDegree<=m:=(f.rootRows52 _ (hz i)).2.2.2
   dsimp only[load]
   rw[ite_eq_right eq]
   fin_cases l<;>simp[row,-map_pow]
   ·exact da
   ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact da)
   ·exact db'
   ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact db')
  have hd:=f.hd
  by_cases un:U=0
  ·rw[un,natDegree_zero];omega
  rw[Matrix.cramer_apply] at eq
  have v:=det_degree _ load db
  rw[<-eq,natDegree_mul f.hn un] at v
  rcases hi with rfl|rfl<;>simp[load,m,Fin.sum_univ_four] at v<;>omega
 have vc60 (j:Fin 4):(A.cramer B j).natDegree<=2097148+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree+f.H.natDegree:=by
  rw[Matrix.cramer_apply]
  apply (det_degree _ (fun i=> if i=j then 2097148+(min 326290 (317345+21*f.roots52.natDegree/100))+f.roots52.natDegree+f.H.natDegree else (min 326290 (317345+21*f.roots52.natDegree/100))+f.roots52.natDegree) ?_).trans
  ·fin_cases j<;>simp[Fin.sum_univ_four]<;>omega
  intro i l
  by_cases eq:l=j
  ·subst l
   rw[ite_eq_left rfl,Matrix.updateCol_self]
   exact f.cf60 _ (hz i)
  rw[ite_eq_right eq,Matrix.updateCol_ne eq,e i]
  have a:=(f.rootRows52 _ (hz i)).2.2.1
  have b:=(f.rootRows52 _ (hz i)).2.2.2
  fin_cases l<;>simp[row,-map_pow]
  ·exact a
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact a)
  ·exact b
  ·exact natDegree_mul_le.trans (by rw[<-map_pow,natDegree_C,zero_add];exact b)
 have cap:=uAsg f.H.natDegree A B bd (fun i=> f.cf _ (hz i))
 have sol:=f.cramer_fit A B fit
 obtain ⟨v0,vh0⟩:=f.v_aux _ _ f.Y0 (sol 0)
 obtain ⟨v1,vh1⟩:=f.v_aux _ _ f.Y1 (sol 1)
 obtain ⟨U0,u0,uh0,ud0,ue0,coord0⟩:=f.u_aux _ _ f.Y0 (sol 2) (uc 2 (.inl rfl))
 obtain ⟨U1,u1,uh1,ud1,ue1,coord1⟩:=f.u_aux _ _ f.Y1 (sol 3) (uc 3 (.inr rfl))
 have v:=And.intro (f.uBlP A z hz e bd col)
  (And.intro (f.uBlS A bd col) (f.uBlR A z hz e bd col))
 refine ⟨⟨A.det,an,cap.1,![U0,U1],![A.cramer B 0,A.cramer B 1],![u0,u1],![v0,v1],?_,?_,?_,?_,?_,?_⟩ ,⟨v.1,v.2.1,v.2.2,?_,?_,?_,?_⟩⟩
 ·intro i
  have hu:=f.hu
  fin_cases i
  ·change U0.natDegree<=3589180;omega
  ·change U1.natDegree<=3589180;omega
 ·intro i;fin_cases i
  ·exact (cap.2 0).trans (Nat.add_le_add_left f.hu _)
  ·exact (cap.2 1).trans (Nat.add_le_add_left f.hu _)
 ·intro i;fin_cases i
  ·exact ud0
  ·exact ud1
 ·intro i;fin_cases i
  ·exact cap.2 0
  ·exact cap.2 1
 ·intro i;fin_cases i
  ·exact uh0
  ·exact uh1
 ·intro i;fin_cases i
  ·exact vh0
  ·exact vh1
 ·intro i;fin_cases i
  ·apply f.uAsf A z hz e B fit 0 (.inl rfl) v0
   change A.cramer B 0+A.det*f.Y0^4=f.H^3*v0
   rw[vh0,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  ·apply f.uAsf A z hz e B fit 1 (.inr rfl) v1
   change A.cramer B 1+A.det*f.Y1^4=f.H^3*v1
   rw[vh1,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
 ·intro i;fin_cases i
  ·exact f.uAse A z hz e B full67 2 (.inl rfl) u0 coord0
  ·exact f.uAse A z hz e B full67 3 (.inr rfl) u1 coord1
 ·intro i;fin_cases i
  ·exact uc53 2 (.inl rfl) U0 ue0
  ·exact uc53 3 (.inr rfl) U1 ue1
 ·intro i;fin_cases i
  ·exact vc60 0
  ·exact vc60 1
end
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
def part (A:Fin 2->K[X]) (t:K[X]):=A 0+t*A 1
theorem part_deg {A:Fin 2->K[X]} {n:ℕ} (d: ∀ i,(A i).natDegree<=n)
 (z:K) (k:ℕ):(part A (C z^k)).natDegree<=n:=by
 refine (natDegree_add_le _ _).trans (max_le (d 0) (natDegree_mul_le.trans ?_))
 rw[<-map_pow,natDegree_C,zero_add]
 exact d 1
theorem u_part (x:K[X]):
 part s.U (x^2)=s.D*(f.Y0+x*f.Y1)^2+f.H^2*part s.u (x^2):=by
 rw[part,s.ui,s.ui,add_pow_char _ _ 2]
 simp[recv,part]
 ring
theorem v_part (x:K[X]):
 part s.V (x^4)=s.D*(f.Y0+x*f.Y1)^4+f.H^3*part s.v (x^4):=by
 rw[part,s.vi,s.vi,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2]
 simp[recv,part]
 ring
theorem eq_row (z:K) (hz:z∈S):
 f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)=s.D*f.c z/\
 s.D∣f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2):=by
 obtain ⟨J,fit⟩:=f.fit z hz
 let R:=f.a z*part s.V (C (z^q)^4)+f.H*f.b z*part s.U (C (z^q)^2)
 let r:=f.a z*part s.v (C (z^q)^4)+f.b z*part s.u (C (z^q)^2)
 have e:R+s.D*f.c z=f.H^3*(r+s.D*J):=by
  unfold R r
  rw[s.u_part,s.v_part]
  linear_combination s.D*fit
 have E:r+s.D*J=0:=by
  by_contra n
  have d:=congrArg natDegree e
  rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
  have d1:=((natDegree_add_le _ _).trans (max_le_max
   (natDegree_mul_le.trans (Nat.add_le_add (f.ad _ hz) (part_deg s.sharpV (z^q) 4)))
   (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (le_refl f.H.natDegree) (f.bd _ hz))) (part_deg s.ud (z^q) 2)))))
  have d2:=(natDegree_add_le R (s.D*f.c z)).trans (max_le_max d1
   (natDegree_mul_le.trans (Nat.add_le_add s.dd (f.cf z hz))))
  have:=f.hd
  omega
 rw[E,mul_zero] at e
 constructor
 ·change R=s.D*f.c z
  linear_combination e-s.D*f.c z*CharTwo.two_eq_zero (R:=K[X])
 ·change s.D∣r
  exact ⟨J,by linear_combination E-s.D*J*CharTwo.two_eq_zero (R:=K[X])⟩
end
section
def W (i:Fin 2):=f.H*(s.u i)^2+s.D*s.v i
noncomputable def T (i:Fin 2):=(s.D*s.u i).derivative
theorem W_eq (i:Fin 2):
 f.H^3*s.W i=(s.U i)^2+s.D*s.V i:=by
 rw[W,s.ui,s.vi,add_pow_char _ _ 2]
 linear_combination -s.D^2*(f.recv i)^4*CharTwo.two_eq_zero (R:=K[X])
theorem T_eq (i:Fin 2):
 f.H^2*s.T i=(s.D*s.U i).derivative:=by
 rw[s.ui,show s.D*(s.D*(f.recv i)^2+f.H^2*s.u i)=
  (s.D*f.recv i)^2+f.H^2*(s.D*s.u i) by ring,derivative_add,uc9,
  derivative_mul,uc9,zero_mul,zero_add,zero_add]
 rfl
theorem T_flat (i:Fin 2):(s.T i).derivative=0:=ukK _
theorem uAow (root:s.Initial52) (i:Fin 2):(s.W i).natDegree<=8*(min 326290 (317345+21*f.roots52.natDegree/100))+8*f.roots52.natDegree-2097156:=by
 by_cases n:s.W i=0
 ·simp[n]
 have d:=congrArg natDegree (s.W_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_add_le ((s.U i)^2) (s.D*s.V i)
 rw[natDegree_pow] at b
 have b1:=root.udeg53 i
 have up:=f.hu
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.V i)
 have:=root.vdeg60 i
 have:=root.local52
 omega
theorem T_deg (i:Fin 2) (n:s.T i≠0):
 (s.T i).natDegree+605125<=s.D.natDegree:=by
 have d:=congrArg natDegree (s.T_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have b1:=s.sharpU i
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
theorem u9s (root:s.Initial52) (i:Fin 2) (n:s.T i≠0):
 (s.T i).natDegree+2097157<=s.D.natDegree+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree:=by
 have d:=congrArg natDegree (s.T_eq i)
 rw[natDegree_mul (pow_ne_zero _ f.hn) n,natDegree_pow] at d
 have b:=natDegree_derivative_le (s.D*s.U i)
 have b1:=root.udeg53 i
 have b2:=natDegree_mul_le (p:=s.D) (q:=s.U i)
 have:=f.hd
 omega
theorem uAor (root:s.Initial52) (i:Fin 2):f.roots52^12∣s.T i:=by
 have fl:(f.roots52^12).derivative=0:=by
  rw[show (12:ℕ)=6*2 from rfl,pow_mul,uc9]
 have v:f.roots52^12∣s.D*s.u i:=by
  rw[show f.roots52^12=f.roots52^6*f.roots52^6 by ring]
  exact mul_dvd_mul root.triple52 (root.uroot53 i)
 obtain ⟨p,e⟩:=v
 rw[T,e,derivative_mul,fl,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem uDHb (root:s.Initial52) (i j:Fin 2):
 s.W i*(s.T j)^2=s.W j*(s.T i)^2\/
  ∃r:K[X],r≠0/\s.W i*(s.T j)^2+s.W j*(s.T i)^2=s.D*r/\
   f.roots52^29∣r/\EuclideanDomain.gcd s.D (s.D.derivative^2)*f.roots52^12∣r/\
   r.natDegree+6291470<=20*(317345+21*f.roots52.natDegree/100)+20*f.roots52.natDegree/\
   r.natDegree+6291470<=s.D.natDegree+16*(317345+21*f.roots52.natDegree/100)+16*f.roots52.natDegree/\
   f.roots52.natDegree<=11548:=by
 by_cases eq:s.W i*(s.T j)^2=s.W j*(s.T i)^2
 ·exact Or.inl eq
 right
 have pos:s.W i*(s.T j)^2+s.W j*(s.T i)^2≠0:=by
  intro zz
  apply eq
  exact (eq_neg_of_add_eq_zero_left zz).trans (CharTwo.neg_eq _)
 let V:=s.v i*(s.T j)^2+s.v j*(s.T i)^2+
  f.H*s.D*((s.u i)^2*(s.u j).derivative^2+(s.u j)^2*(s.u i).derivative^2)
 have q:s.W i*(s.T j)^2+s.W j*(s.T i)^2=s.D*V:=by
  unfold V W T
  rw[derivative_mul,derivative_mul,add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination f.H*(s.u i)^2*(s.u j)^2*s.D.derivative^2*CharTwo.two_eq_zero (R:=K[X])
 have sq (k:Fin 2):f.roots52^24∣(s.T k)^2:=by
  rw[show (24:ℕ)=12*2 from rfl,pow_mul]
  exact pow_dvd_pow_of_dvd (s.uAor root k) 2
 have esc (k l:Fin 2):f.roots52^24∣(s.u k)^2*(s.u l).derivative^2:=by
  obtain ⟨p,hp⟩:=root.uroot53 k
  obtain ⟨q,hq⟩:=root.uroot53 l
  have hd:(f.roots52^6).derivative=0:=by
   rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
  rw[hp,hq,derivative_mul,hd,zero_mul,zero_add]
  exact ⟨p^2*q.derivative^2,by ring⟩
 have vsq (k l:Fin 2):f.roots52^29∣s.v k*(s.T l)^2:=by
  rw[show f.roots52^29=f.roots52^5*f.roots52^24 by ring]
  exact mul_dvd_mul (root.vroot64 k) (sq l)
 have vd:f.roots52^29∣V:=by
  unfold V
  apply dvd_add (dvd_add (vsq i j) (vsq j i))
  rw[show f.roots52^29=f.roots52^5*f.roots52^24 by ring]
  exact mul_dvd_mul (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:(5:ℕ)<=6)).trans root.triple52) _) (dvd_add (esc i j) (esc j i))
 have vn:V≠0:=right_ne_zero_of_mul (q ▸ pos:s.D*V≠0)
 let G:=EuclideanDomain.gcd s.D (s.D.derivative^2)
 have gd:G∣s.D:=EuclideanDomain.gcd_dvd_left _ _
 have gt (k:Fin 2):G*f.roots52^12∣(s.T k)^2:=by
  obtain ⟨p,hp⟩:=root.uroot53 k
  have hd:(f.roots52^6).derivative=0:=by
   rw[show (6:ℕ)=3*2 by decide,pow_mul,uc9]
  rw[T,derivative_mul,hp,derivative_mul,hd,zero_mul,zero_add,add_pow_char _ _ 2,mul_pow,mul_pow s.D]
  have ss (P:K[X]):f.roots52^12∣(f.roots52^6*P)^2:=by
   rw[mul_pow,<-pow_mul]
   exact dvd_mul_right _ _
  exact dvd_add (mul_dvd_mul (EuclideanDomain.gcd_dvd_right _ _) (ss p)) (mul_dvd_mul (dvd_pow gd (by decide)) (ss _))
 have gv:G*f.roots52^12∣V:=by
  have h:f.roots52^12∣f.roots52^24:=pow_dvd_pow _ (by decide)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right (gt j) _) (dvd_mul_of_dvd_right (gt i) _))
   (mul_dvd_mul (dvd_mul_of_dvd_right gd _) (h.trans (dvd_add (esc i j) (esc j i))))
 refine ⟨V,vn,q,vd,gv,?_⟩
 let u:=f.roots52.natDegree
 let m:=min 326290 (317345+21*u/100)+u
 have degree (x y:Fin 2) (n:s.W x*(s.T y)^2≠0):
  (s.W x*(s.T y)^2).natDegree+6291470<=2*s.D.natDegree+16*m:=by
  have ny:s.T y≠0:=by intro e;apply n;simp[e]
  have d:=natDegree_mul_le (p:=s.W x) (q:=(s.T y)^2)
  rw[natDegree_pow] at d
  have:=s.u9s root y ny
  have:=s.uAow root x
  unfold m u
  omega
 have d:(s.D*V).natDegree+6291470<=2*s.D.natDegree+16*m:=by
  rw[<-q]
  by_cases e:s.W i*(s.T j)^2=0
  ·rw[e,zero_add] at pos ⊢
   exact degree _ _ pos
  by_cases e':s.W j*(s.T i)^2=0
  ·rw[e',add_zero] at pos ⊢
   exact degree _ _ pos
  have:=degree i j e
  have:=degree j i e'
  have:=natDegree_add_le (s.W i*(s.T j)^2) (s.W j*(s.T i)^2)
  omega
 rw[natDegree_mul s.dn vn] at d
 have low:=natDegree_le_of_dvd vd vn
 rw[natDegree_pow] at low
 have hi:=root.local52
 have hh:=f.hu
 unfold m u at d
 omega
end
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthMatrixJets47
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6200
private theorem uA23 {D Z₀ G R S A B:K[X]}
 (h:D*Z₀∣R+A) (k:D*Z₀∣S+B) (g:D∣G*R) (l:D∣G*S):
 D^2*Z₀∣G*(R*S-A*B):=by
 obtain ⟨x,hx⟩:=h
 obtain ⟨y,hy⟩:=k
 obtain ⟨u,hu⟩:=g
 obtain ⟨v,hv⟩:=l
 refine ⟨x*v+y*u-G*Z₀*x*y,?_⟩
 linear_combination -G*B*hx-G*(D*Z₀*x-R)*hy+D*Z₀*y*hu+D*Z₀*x*hv
private theorem uBgU {D Z₀ G L M R S a b c d k l m n U i j x y:K[X]}
 (h:D*Z₀∣L*(i*j)+a*b*U*k) (t:D*Z₀∣M*(x*y)+c*d*U*l)
 (p:D*Z₀∣R*(i*x)+a*c*U*m) (q:D*Z₀∣S*(j*y)+b*d*U*n)
 (g:D∣G*L) (f:D∣G*M) (u:D∣G*R) (v:D∣G*S)
 (hi:IsCoprime D i) (hj:IsCoprime D j) (hx:IsCoprime D x) (hy:IsCoprime D y)
 (yd:Z₀∣D):
 D^2*Z₀∣G*(L*M*(m*n)-R*S*(k*l)):=by
 have add {A B:K[X]} (e:D∣G*A):D∣G*(A*B):=by
  rw[<-mul_assoc]
  exact dvd_mul_of_dvd_left e _
 have cop:=(hi.mul_right hj).mul_right (hx.mul_right hy)
 apply (cop.pow_left.mul_left (cop.of_isCoprime_of_dvd_left yd)).dvd_of_dvd_mul_right
 obtain ⟨r,er⟩:=uA23 h t (add g) (add f)
 obtain ⟨s,es⟩:=uA23 p q (add u) (add v)
 refine ⟨r*(m*n)-s*(k*l),?_⟩
 linear_combination (m*n)*er-(k*l)*es
theorem uCGO {D Z₀ G L M R S a b c d k l m n U i j x y:K[X]}
 (h:D*Z₀∣L*(i*j)+a*b*U*k) (t:D*Z₀∣M*(x*y)+c*d*U*l)
 (p:D*Z₀∣R*(i*x)+a*c*U*m) (q:D*Z₀∣S*(j*y)+b*d*U*n)
 (g:D∣G*L) (f:D∣G*M) (u:D∣G*R) (v:D∣G*S)
 (hi:IsCoprime D i) (hj:IsCoprime D j) (hx:IsCoprime D x) (hy:IsCoprime D y)
 (yd:Z₀∣D)
 (yn:Z₀≠0) (dnD:D≠0) (gn:G≠0) (dg:G.natDegree<=220802)
 (dl:L.natDegree+2097157<=D.natDegree+6*327711+Z₀.natDegree/2)
 (dm:M.natDegree+2097157<=D.natDegree+6*327711+Z₀.natDegree/2)
 (dr:R.natDegree+2097157<=D.natDegree+6*327711+Z₀.natDegree/2)
 (ds:S.natDegree+2097157<=D.natDegree+6*327711+Z₀.natDegree/2)
 (dk:k.natDegree=0) (dk':l.natDegree=0) (dm':m.natDegree=0) (dn:n.natDegree=0):
 L*M*(m*n)=R*S*(k*l):=by
 have dd:=uBgU h t p q g f u v hi hj hx hy yd
 by_contra neq
 have low:=natDegree_le_of_dvd dd (mul_ne_zero gn (sub_ne_zero.mpr neq))
 rw[natDegree_mul (pow_ne_zero _ dnD) yn,natDegree_pow,natDegree_mul gn (sub_ne_zero.mpr neq)] at low
 have ab:=natDegree_mul_le (p:=L) (q:=M)
 have ac:=natDegree_mul_le (p:=R) (q:=S)
 have mn:=natDegree_mul_le (p:=m) (q:=n)
 have kl:=natDegree_mul_le (p:=k) (q:=l)
 have lm:=natDegree_mul_le (p:=L*M) (q:=m*n)
 have rs:=natDegree_mul_le (p:=R*S) (q:=k*l)
 have both:=natDegree_sub_le (L*M*(m*n)) (R*S*(k*l))
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
theorem uCdK {Z₀ a b A B D u v w U g r t z y Xz Xy:K[X]}
 (su:Xz=(D*u).derivative) (sU:Xy=(D*U).derivative)
 (da:D∣a*(v+z^2*w)+b*u) (dA:D∣A*(v+y^2*w)+B*U)
 (tz:Xz=g*(r+z*t)) (ty:Xy=g*(r+y*t))
 (yd:Z₀∣D.derivative) (yu:Z₀∣u.derivative) (yU:Z₀∣U.derivative):
 D*Z₀∣(b*A*Xy+B*a*Xz)*((r+z*t)*(r+y*t))+
  a*A*(D.derivative*(v*t^2+w*r^2))*(z^2+y^2):=by
 obtain ⟨p,pa⟩:=da
 obtain ⟨q,pA⟩:=dA
 have h {a b m n T p:K[X]} (e:T=(D*m).derivative) (d:a*n+b*m=D*p):
  b*T+a*D.derivative*n=D*(b*m.derivative+D.derivative*p):=by
  rw[e,derivative_mul]
  linear_combination D.derivative*d
 have s:=h su pa
 have S:=h sU pA
 have swap:Xz*(r+y*t)=Xy*(r+z*t):=by rw[tz,ty];ring
 have eql:(v+z^2*w)*(r+y*t)^2+(v+y^2*w)*(r+z*t)^2=(v*t^2+w*r^2)*(z^2+y^2):=by
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination (v*r^2+w*z^2*y^2*t^2)*CharTwo.two_eq_zero (R:=K[X])
 have aux:Z₀∣A*(r+y*t)^2*(b*u.derivative+D.derivative*p)+a*(r+z*t)^2*(B*U.derivative+D.derivative*q):=
  dvd_add (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right yu _) (dvd_mul_of_dvd_left yd _)) _)
   (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right yU _) (dvd_mul_of_dvd_left yd _)) _)
 refine (mul_dvd_mul (dvd_refl D) aux).trans (dvd_of_eq ?_)
 symm
 linear_combination A*(r+y*t)^2*s+a*(r+z*t)^2*S+(B*a*(r+z*t)-b*A*(r+y*t))*swap-a*A*D.derivative*eql
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
private theorem uDA3 {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:5<=S.card)
 {M a b c d e:K[X]}
 (f:∀z∈S,M∣ugz (zc47 q z) a b c d+(zc47 q z)^4*e):
 M∣b/\M∣d:=by
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< S.card)
 let x:=zc47 q i
 have k:4<=(S.erase i).card:=by rw[Finset.card_erase_of_mem hi];omega
 have w:∀z∈S.erase i,M∣ugz (zc47 q z) (b+x*c+x^2*d+x^3*e) (c+x*d+x^2*e) (d+x*e) e:=by
  intro z hz
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hz
  apply (uoh hq n).dvd_mul_left.mp
  convert dvd_sub (f z m) (f i hi) using 1
  unfold ugz x
  ring
 obtain ⟨b0,c0,d0,e0⟩:=u4A hq k w
 have d1:M∣d:=(dvd_add_left (dvd_mul_of_dvd_right e0 x)).mp d0
 have c1:M∣c:=(dvd_add_left (dvd_mul_of_dvd_right d1 x)).mp ((dvd_add_left (dvd_mul_of_dvd_right e0 _)).mp c0)
 exact ⟨(dvd_add_left (dvd_mul_of_dvd_right c1 x)).mp ((dvd_add_left (dvd_mul_of_dvd_right d1 _)).mp
  ((dvd_add_left (dvd_mul_of_dvd_right e0 _)).mp b0)),d1⟩
theorem odd73 {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:5<=S.card)
 {M r t u w v j E B F G:K[X]}
 (h:∀z∈S,M∣(r+zc47 q z*t)*(u+zc47 q z*w)*(E+(zc47 q z)^2*B)+
  (v+(zc47 q z)^2*j)*(F+(zc47 q z)^2*G)):
 ∀x:K[X],M∣(r*w+t*u)*(E+x^2*B):=by
 have f:∀z∈S,M∣ugz (zc47 q z) (r*u*E+v*F) ((r*w+t*u)*E)
  (t*w*E+r*u*B+v*G+j*F) ((r*w+t*u)*B)+(zc47 q z)^4*(t*w*B+j*G):=by
  intro z hz
  convert h z hz using 1
  unfold ugz
  ring
 obtain ⟨a,b⟩:=uDA3 hq hs f
 intro x
 rw[mul_add,mul_left_comm _ (x^2)]
 exact dvd_add a (dvd_mul_of_dvd_right b _)
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
noncomputable def line73 (r t:K[X]) (q:ℕ) (i:K):=r+zc47 q i*t
noncomputable def gap73 (q:ℕ) (i j:K):=(zc47 q i)^2+(zc47 q j)^2
noncomputable def uoR (a b:K->K[X]) (r t:K[X]) (q:ℕ) (i j:K):=
 b i*a j*line73 r t q j+b j*a i*line73 r t q i
theorem uAe9 {q:ℕ} (hq:q=1\/q=2) {i j:K} (e:i≠j):IsUnit (gap73 q i j):=by
 have h:=(uoh hq e).pow 2
 rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2] at h
 exact h
private theorem aux73 {M x u v r a b A B C₀ D₀:K[X]} (c:IsCoprime M a)
 (d:M∣a*v+b*u) (h:(b*A+B*a*r)*x=(b*C₀+D₀*a*r)):
 M∣r*u*(B*x-D₀)+v*(C₀-A*x):=by
 apply c.dvd_of_dvd_mul_left
 obtain ⟨m,e⟩:=d
 refine ⟨m*(C₀-A*x),?_⟩
 linear_combination u*h+(C₀-A*x)*e
theorem uDAO {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:5<=S.card)
 {a b:K->K[X]} {r t u w v j M:K[X]}
 (ca:∀z∈S,IsCoprime M (a z))
 (rows:∀z∈S,M∣a z*(v+(zc47 q z)^2*j)+b z*line73 u w q z)
 (i k l:K) (ik:i≠k) (il:i≠l)
 (bb:IsCoprime M (b i)) (bk:IsCoprime M (uoR a b r t q k l))
 (cross:∀z∈S,uoR a b r t q z i*uoR a b r t q k l*(gap73 q z k*gap73 q i l)=
  uoR a b r t q z k*uoR a b r t q i l*(gap73 q z i*gap73 q k l)):
 M∣r*w+t*u:=by
 let h:=uoR a b r t q k l*gap73 q i l
 let g:=uoR a b r t q i l*gap73 q k l
 let A:=a i*line73 r t q i
 let B:=a k*line73 r t q k
 let E:=b i*h*(zc47 q k)^2-b k*g*(zc47 q i)^2
 let C₀:=b i*h-b k*g
 let F:=B*g*(zc47 q i)^2-A*h*(zc47 q k)^2
 let G:=B*g-A*h
 have f:∀z∈S,M∣line73 r t q z*line73 u w q z*(E+(zc47 q z)^2*C₀)+
  (v+(zc47 q z)^2*j)*(F+(zc47 q z)^2*G):=by
  intro z hz
  have p:(b z*A+b i*a z*line73 r t q z)*(h*gap73 q z k)=
   b z*(B*(g*gap73 q z i))+b k*(g*gap73 q z i)*a z*line73 r t q z:=by
   have hh:=cross z hz
   unfold h g A B uoR at *
   linear_combination hh
  have d:=aux73 (ca z hz) (rows z hz) p
  convert d using 1
  unfold E C₀ F G gap73
  ring
 have h0:=odd73 (M:=M) (r:=r) (t:=t) (u:=u) (w:=w) (v:=v) (j:=j)
  (E:=E) (B:=C₀) (F:=F) (G:=G) hq hs f (zc47 q i)
 have eq:E+(zc47 q i)^2*C₀=b i*h*gap73 q i k:=by
  unfold E C₀ gap73
  linear_combination -(b k*g*(zc47 q i)^2)*CharTwo.two_eq_zero (R:=K[X])
 rw[eq] at h0
 have cun {x:K[X]} (h:IsUnit x):IsCoprime M x:=by
  obtain ⟨y,hy⟩:=h.exists_right_inv
  exact ⟨0,y,by rw[zero_mul,zero_add,mul_comm,hy]⟩
 exact ((bb.mul_right (bk.mul_right (cun (uAe9 hq il)))).mul_right (cun (uAe9 hq ik))).dvd_of_dvd_mul_right h0
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
theorem uCbe {D p:K[X]} {e:ℕ} (pd:p^(e+1)∣D)
 {q:ℕ} (hq:q=1\/q=2) {S:Finset K} (hs:5<=S.card)
 {a b:K->K[X]} {r t u w v j H:K[X]}
 (hp:Prime p)
 (ca:∀z∈S,¬p∣a z)
 (rows:∀z∈S,D∣a z*(v+(zc47 q z)^2*j)+b z*line73 u w q z)
 (raw:D∣D.derivative*(r*w+t*u))
 (high:H*(r*w+t*u)^2+D*(v*t^2+j*r^2)=0)
 (cross:∀z∈S,∀i∈S,∀k∈S,∀l∈S,
  uoR a b r t q z i*uoR a b r t q k l*(gap73 q z k*gap73 q i l)=
   uoR a b r t q z k*uoR a b r t q i l*(gap73 q z i*gap73 q k l)):
 p^(e+1)∣D.derivative*(v*t^2+j*r^2):=by
 by_contra miss
 have pw:p^e∣D.derivative:=by simpa using pow_sub_one_dvd_derivative_of_pow_dvd pd
 have pn:p∣D:=(dvd_pow_self p (by omega:e+1≠0)).trans pd
 have good:¬p∣v*t^2+j*r^2:=fun z=> miss (by rw[pow_succ];exact mul_dvd_mul pw z)
 have hit:p∣r*w+t*u:=by
  by_contra hn
  have cr:IsCoprime (p^(e+1)) (r*w+t*u):=(hp.irreducible.coprime_iff_not_dvd.mpr hn).pow_left
  exact miss (dvd_mul_of_dvd_left (cr.dvd_of_dvd_mul_right (pd.trans raw)) _)
 have anti (i:K) (hi:i∈S) (k:K) (hk:k∈S) (ne:i≠k):
  ¬p∣uoR a b r t q i k:=by
  intro div
  let x:=zc47 q i
  let y:=zc47 q k
  have swap:p∣line73 u w q k*line73 r t q i+line73 u w q i*line73 r t q k:=by
   obtain ⟨m,hm⟩:=hit
   refine ⟨m*(x+y),?_⟩
   unfold line73
   change (u+y*w)*(r+x*t)+(u+x*w)*(r+y*t)=_
   linear_combination (x+y)*hm+(u*r+x*y*w*t)*CharTwo.two_eq_zero (R:=K[X])
  have rel:p∣b i*line73 u w q i*(line73 r t q k)^2*a k+
   b k*line73 u w q k*(line73 r t q i)^2*a i:=by
   obtain ⟨d,de⟩:=div
   obtain ⟨m,me⟩:=swap
   unfold uoR at de
   refine ⟨d*line73 u w q i*line73 r t q k+m*b k*a i*line73 r t q i,?_⟩
   linear_combination line73 u w q i*line73 r t q k*de+b k*a i*line73 r t q i*me-
    (b k*a i*line73 r t q i*line73 u w q i*line73 r t q k)*CharTwo.two_eq_zero (R:=K[X])
  have ds:p∣a i*a k*((v+x^2*j)*(line73 r t q k)^2+(v+y^2*j)*(line73 r t q i)^2):=by
   obtain ⟨d,de⟩:=pn.trans (rows i hi)
   obtain ⟨g,ge⟩:=pn.trans (rows k hk)
   obtain ⟨m,me⟩:=rel
   refine ⟨d*a k*(line73 r t q k)^2+g*a i*(line73 r t q i)^2-m,?_⟩
   unfold x y
   linear_combination a k*(line73 r t q k)^2*de+a i*(line73 r t q i)^2*ge-me
  have eq:(v+x^2*j)*(line73 r t q k)^2+(v+y^2*j)*(line73 r t q i)^2=
   gap73 q i k*(v*t^2+j*r^2):=by
   unfold line73 gap73
   rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
   unfold x y
   linear_combination (v*r^2+j*(zc47 q i)^2*(zc47 q k)^2*t^2)*CharTwo.two_eq_zero (R:=K[X])
  rw[eq] at ds
  exact good ((uAe9 hq ne).dvd_mul_left.mp ((hp.dvd_or_dvd ds).resolve_left
   (fun d=> (hp.dvd_or_dvd d).elim (ca i hi) (ca k hk))))
 obtain ⟨i,hi,bi⟩:∃i∈S,¬p∣b i:=by
  by_contra! h
  obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0<S.card)
  have c:=Finset.card_erase_of_mem hi
  obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
  obtain ⟨n,m⟩:=Finset.mem_erase.mp hk
  exact anti k m i hi n (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h k m) _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h i hi) _) _))
 have c:=Finset.card_erase_of_mem hi
 obtain ⟨k,hk⟩:=Finset.card_pos.mp (by omega:0<(S.erase i).card)
 have d:=Finset.card_erase_of_mem hk
 obtain ⟨l,hl⟩:=Finset.card_pos.mp (by omega:0<((S.erase i).erase k).card)
 obtain ⟨ki,ks⟩:=Finset.mem_erase.mp hk
 obtain ⟨lk,ml⟩:=Finset.mem_erase.mp hl
 obtain ⟨li,ls⟩:=Finset.mem_erase.mp ml
 have cc {y:K[X]} (n:¬p∣y):IsCoprime (p^(e+1)) y:=(hp.irreducible.coprime_iff_not_dvd.mpr n).pow_left
 have dd:=uDAO hq hs (fun z hz=>cc (ca z hz)) (fun z hz=>pd.trans (rows z hz))
  i k l ki.symm li.symm (cc bi) (cc (anti k ks l ls lk.symm)) (fun z hz=>cross z hz i hi k ks l ls)
 have uc9 (x:K[X]):(x^2).derivative=0:=by
  rw[pow_two,derivative_mul,mul_comm,CharTwo.add_self_eq_zero]
 have dl:=congrArg derivative high
 rw[derivative_add,derivative_mul,uc9,mul_zero,add_zero,derivative_mul,derivative_zero] at dl
 apply miss
 rw[show D.derivative*(v*t^2+j*r^2)=-(H.derivative*(r*w+t*u)^2+D*(v*t^2+j*r^2).derivative) by linear_combination dl]
 exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right (dvd_pow dd (by decide)) _) (dvd_mul_of_dvd_left pd _))
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 180000
set_option maxRecDepth 6400
theorem uBCT (S:Finset K) (a:K->K[X]) (D:K[X]) (dn:D≠0):
 ∃ U⊆S,S.card<=U.card+4*D.natDegree/\
  ∀p:K[X],Prime p->p∣D->∀z∈U,¬p∣a z->5<=(S.filter fun i=>¬p∣a i).card:=by
 by_cases h:IsUnit D
 ·refine ⟨S,Finset.Subset.rfl,by omega,?_⟩
  intro p hp pd
  exact False.elim (hp.not_dvd_one (pd.trans (h.dvd)))
 obtain ⟨w,hw,c,dc⟩:=WfDvdMonoid.exists_irreducible_factor h dn
 have cn:c≠0:=by intro n;apply dn;rw[dc,n,mul_zero]
 have d:D.natDegree=w.natDegree+c.natDegree:=by rw[dc,natDegree_mul hw.ne_zero cn]
 have pos:0<w.natDegree:=hw.natDegree_pos
 have lt:c.natDegree<D.natDegree:=by omega
 obtain ⟨T,ts,sz,pr⟩:=uBCT S a c cn
 let Z₀:=S.filter fun i=>¬w∣a i
 let E:=if Z₀.card<5 then Z₀ else ∅
 have card:E.card<=4:=by unfold E;split_ifs <;> first | omega | simp
 refine ⟨T\E,(Finset.sdiff_subset).trans ts,?_,?_⟩
 ·have:=Finset.card_le_card_sdiff_add_card (s:=T) (t:=E)
  omega
 intro p hp pd z hz n
 obtain ⟨m,k⟩:=Finset.mem_sdiff.mp hz
 rw[dc] at pd
 rcases hp.dvd_or_dvd pd with pw|pc
 ·have wp:w∣p:=((hp.irreducible.dvd_symm hw pw))
  have eq:Z₀=(S.filter fun i=>¬p∣a i):=by
   ext i
   simp only[Z₀,Finset.mem_filter]
   exact and_congr_right' (not_congr ⟨pw.trans,wp.trans⟩)
  rw[<-eq]
  by_contra! h
  apply k
  rw[show E=Z₀ by simp[E,h]]
  exact Finset.mem_filter.mpr ⟨ts m,fun e=>n (pw.trans e)⟩
 ·exact pr p hp pc z m n
termination_by D.natDegree
theorem uAeT {D:K[X]} (dn:D≠0) {q:ℕ} (hq:q=1\/q=2)
 {S:Finset K} {a b:K->K[X]} {r t u w v j H:K[X]}
 (rows:∀z∈S,D∣a z*(v+(zc47 q z)^2*j)+b z*line73 u w q z)
 (raw:D∣D.derivative*(r*w+t*u))
 (high:H*(r*w+t*u)^2+D*(v*t^2+j*r^2)=0)
 (cross:∀z∈S,∀i∈S,∀k∈S,∀l∈S,
  uoR a b r t q z i*uoR a b r t q k l*(gap73 q z k*gap73 q i l)=
   uoR a b r t q z k*uoR a b r t q i l*(gap73 q z i*gap73 q k l))
 {z y:K} {L:K[X]} (t0:IsCoprime D (line73 r t q z)) (t1:IsCoprime D (line73 r t q y))
 (pr:∀p:K[X],Prime p->p∣D->¬p∣a z->5<=(S.filter fun i=>¬p∣a i).card)
 (rel:D∣L*(line73 r t q z*line73 r t q y)+a z*a y*(D.derivative*(v*t^2+j*r^2))*gap73 q z y):
 D∣L:=by
 apply (t0.mul_right t1).dvd_of_dvd_mul_right
 apply (dvd_add_left _).mp rel
 apply dvd_mul_of_dvd_left
 apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le dn).mpr
 intro p hp
 apply ENat.forall_natCast_le_iff_le.mp
 intro n
 rw[<-pow_dvd_iff_le_emultiplicity,<-pow_dvd_iff_le_emultiplicity]
 intro pd
 cases n with
 | zero=>simp
 | succ e=>
  by_cases bad:p∣a z
  ·have h:p^e∣D.derivative:=by simpa using pow_sub_one_dvd_derivative_of_pow_dvd pd
   rw[pow_succ']
   exact mul_dvd_mul (dvd_mul_of_dvd_left bad _) (dvd_mul_of_dvd_left h _)
  have sz:=pr p hp ((dvd_pow_self p (by omega:e+1≠0)).trans pd) bad
  have sub:=Finset.filter_subset (fun i=>¬p∣a i) S
  apply dvd_mul_of_dvd_right
  exact uCbe pd hq sz hp (fun _ h=>(Finset.mem_filter.mp h).2) (fun i h=>rows i (sub h)) raw high
   (fun z hz i hi k hk l hl=>cross z (sub hz) i (sub hi) k (sub hk) l (sub hl))
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
def ukr (A:P₂) (d:ℕ):Prop:=∀n,(A.coeff n).natDegree<=d
theorem ukr.add {A B:P₂} {d:ℕ} (a:ukr A d) (b:ukr B d):ukr (A+B) d:=by
 intro n
 rw[coeff_add]
 exact (natDegree_add_le _ _).trans (max_le (a _) (b _))
theorem ukr.mul {A B:P₂} {d e:ℕ} (a:ukr A d) (b:ukr B e):ukr (A*B) (d+e):=by
 intro n
 rw[coeff_mul]
 exact natDegree_sum_le_of_forall_le _ _ (fun i _=>natDegree_mul_le.trans (Nat.add_le_add (a _) (b _)))
theorem ukr.const {a:P₁} {d:ℕ} (h:a.natDegree<=d):ukr (C a) d:=by
 intro n
 rw[coeff_C]
 split_ifs <;>simp_all
theorem ukr.xmul {A:P₂} {d:ℕ} (a:ukr A d) (k:ℕ):ukr (A*X^k) d:=by
 intro n
 by_cases h:k<=n
 ·obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h
  rw[add_comm,coeff_mul_X_pow]
  exact a _
 rw[coeff_mul_X_pow' (A) k n]
 simp[h]
theorem ukr.diff {A:P₂} {d:ℕ} (a:ukr A d):ukr A.derivative d:=by
 intro n
 rw[coeff_derivative]
 have g:(↑(n+1):P₁).natDegree=0:=by simp
 exact natDegree_mul_le.trans (by simpa using a (n+1))
theorem ukr.reduce {A:P₂} {d:ℕ} (a:ukr A d) {k:ℕ} (h:k≠0):
 ukr (contract k A) d:=by
 intro n
 rw[coeff_contract h]
 exact a _
theorem ukr.vanish {A:P₂} {d:ℕ} (a:ukr A d) {D:P₁}
 (h:C D∣A) (e:d<D.natDegree):A=0:=by
 apply Polynomial.ext
 intro n
 rw[coeff_zero]
 by_contra no
 exact (not_lt_of_ge (natDegree_le_of_dvd ((C_dvd_iff_dvd_coeff _ _).mp h n) no)) ((a n).trans_lt e)
theorem uBCI {r t:P₁} (_cop:IsCoprime r t) (tn:t≠0)
 {A:P₂} {m:ℕ} (d:ukr A m) (n:A≠0) (h:C t*X+C r∣A):
 r.natDegree<=m/\t.natDegree<=m:=by
 obtain ⟨B,b⟩:=h
 have bn:B≠0:=by intro hz;apply n;rw[b,hz,mul_zero]
 have high:A.leadingCoeff.natDegree<=m:=d _
 have low:A.trailingCoeff.natDegree<=m:=d _
 have lt:(C t*X+C r).leadingCoeff=t:=by
  rw[leadingCoeff,natDegree_add_C,natDegree_mul (C_ne_zero.mpr tn) X_ne_zero]
  simp
 rw[b,leadingCoeff_mul,lt] at high
 refine ⟨?_,(natDegree_le_of_dvd (dvd_mul_right _ _) (mul_ne_zero tn (mt leadingCoeff_eq_zero.mp bn))).trans high⟩
 by_cases rn:r=0
 ·simp[rn]
 have tr:(C t*X+C r).trailingCoeff=r:=by
  rw[trailingCoeff_eq_coeff_zero (by simpa using rn)]
  simp
 rw[b,trailingCoeff_mul,tr] at low
 exact (natDegree_le_of_dvd (dvd_mul_right _ _) (mul_ne_zero rn (mt trailingCoeff_eq_zero.mp bn))).trans low
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
theorem uBWz {A B:P₂} {D d e u v:P₁} {m h:ℕ}
 (a:ukr A m) (b:ukr B m) (du:u.natDegree<=h) (dv:v.natDegree<=h)
 (lt:2*m+h<D.natDegree)
 (rel:C D∣A*(C d+X^2*C e)+B*(C v*X+C u)):
 A*B*C v+(A*B.derivative-A.derivative*B)*(C v*X+C u)=0:=by
 have tv:ukr (C v*X+C u) h:=by
  exact (show ukr (C v*X) h by simpa using (ukr.const dv).xmul 1).add (.const du)
 have delta:ukr (A*B.derivative-A.derivative*B) (m+m):=by
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  exact (a.mul b.diff).add (a.diff.mul b)
 apply ((a.mul b).mul (.const dv) |>.add (delta.mul tv)).vanish (D:=D) _ (by omega)
 obtain ⟨R,f⟩:=rel
 have fd:=congrArg derivative f
 have zero:derivative (X^2:P₂)=0:=by
  rw[pow_two,derivative_mul,mul_comm (derivative X),CharTwo.add_self_eq_zero]
 rw[derivative_add,derivative_mul,derivative_add,derivative_C,derivative_mul,zero,derivative_C,
  zero_mul,mul_zero,zero_add,zero_add,mul_zero,add_zero,derivative_mul,derivative_add,
  derivative_mul,derivative_C,derivative_X,derivative_C,zero_mul,mul_one,zero_add,add_zero,
  derivative_mul,derivative_C,zero_mul,zero_add] at fd
 refine ⟨A*R.derivative-A.derivative*R,?_⟩
 linear_combination A*fd-A.derivative*f
theorem uBl0 {A B:P₂} {r t g:P₁} {m:ℕ} (gn:g≠0) (tn:t≠0)
 (cop:IsCoprime r t) (a:ukr A m) (b:ukr B m) (an:A≠0) (bn:B≠0)
 (eq:A*B*C (g*t)+(A*B.derivative-A.derivative*B)*(C (g*t)*X+C (g*r))=0):
 r.natDegree<=m/\t.natDegree<=m:=by
 have ir:=irreducible_C_mul_X_add_C tn cop.symm.isRelPrime
 have ne:C g≠0:=C_ne_zero.mpr gn
 have dv:C t*X+C r∣A*B*C t:=by
  refine ⟨-(A*B.derivative-A.derivative*B),?_⟩
  apply mul_left_cancel₀ ne
  rw[map_mul,map_mul] at eq
  linear_combination eq
 have nt:¬C t*X+C r∣C t:=by
  intro h
  have d:=natDegree_le_of_dvd h (C_ne_zero.mpr tn)
  rw[natDegree_add_C,natDegree_mul (C_ne_zero.mpr tn) X_ne_zero,natDegree_C,natDegree_X] at d
  omega
 rcases ir.prime.dvd_or_dvd ((ir.prime.dvd_or_dvd dv).resolve_right nt) with h|h
 ·exact uBCI cop tn a an h
 ·exact uBCI cop tn b bn h
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
private theorem uAun {A:P₂} (n:A≠0) {k:ℕ} (hk:k≠0):
 ∃ j:ℕ,contract k (A*X^j)≠0:=by
 let j:=A.natDegree*(k-1)
 refine ⟨j,?_⟩
 intro h
 have w:=congrArg (fun z:P₂=>z.coeff A.natDegree) h
 have ee:A.natDegree*k=A.natDegree+j:=by
  unfold j
  conv => lhs;rw[show k=1+(k-1) by omega,Nat.mul_add,Nat.mul_one]
 rw[coeff_contract hk,ee,coeff_mul_X_pow,coeff_zero] at w
 exact (mt leadingCoeff_eq_zero.mp n) w
private theorem uCCj {A B:P₂} {m k:ℕ} (a:ukr A m) (b:ukr B m) (an:A≠0) (bn:B≠0) (hk:k≠0):
 ∃w:P₂,ukr (A*w) m/\ukr (B*w) m/\contract k (A*w)≠0/\contract k (B*w)≠0:=by
 obtain ⟨i,hi⟩:=uAun an hk
 obtain ⟨j,hj⟩:=uAun bn hk
 by_cases h:contract k (B*X^i)=0
 ·by_cases u:contract k (A*X^j)=0
  ·refine ⟨X^i+X^j,?_,?_,?_,?_⟩
   ·rw[mul_add];exact (a.xmul i).add (a.xmul j)
   ·rw[mul_add];exact (b.xmul i).add (b.xmul j)
   ·rw[mul_add,contract_add hk,u,add_zero];exact hi
   ·rw[mul_add,contract_add hk,h,zero_add];exact hj
  exact ⟨X^j,a.xmul j,b.xmul j,u,hj⟩
 exact ⟨X^i,a.xmul i,b.xmul i,hi,h⟩
theorem uC9L {A B:P₂} {D d e u v r t g:P₁} {m h k:ℕ}
 (a:ukr A m) (b:ukr B m) (an:A≠0) (bn:B≠0) (hk:k≠0)
 (du:u.natDegree<=h) (dv:v.natDegree<=h) (lt:2*m+h<D.natDegree)
 (gn:g≠0) (tn:t≠0) (cop:IsCoprime r t) (ur:u=g*r) (vt:v=g*t)
 (rel:C D∣A*(C d+(X^k)^2*C e)+B*(C v*X^k+C u)):
 r.natDegree<=m/\t.natDegree<=m:=by
 obtain ⟨w,wa,wb,na,nb⟩:=uCCj a b an bn hk
 have p:C D∣contract k (A*w)*(C d+X^2*C e)+contract k (B*w)*(C v*X+C u):=by
  obtain ⟨R,eq⟩:=rel
  refine ⟨contract k (R*w),?_⟩
  have h:=(congrArg (contract k) (show
   A*w*expand P₁ k (C d+X^2*C e)+B*w*expand P₁ k (C v*X+C u)=R*w*expand P₁ k (C D) from by
    simp only[map_add,map_mul,map_pow,expand_X,expand_C]
    linear_combination w*eq))
  rw[contract_add hk,contract_mul_expand hk,contract_mul_expand hk,contract_mul_expand hk,mul_comm (contract k (R*w))] at h
  exact h
 have z:=uBWz (wa.reduce hk) (wb.reduce hk) du dv lt p
 rw[ur,vt] at z
 exact uBl0 gn tn cop (wa.reduce hk) (wb.reduce hk) na nb z
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 300000
set_option maxRecDepth 6200
noncomputable section
def pack73 (T:Finset K) (a:K->P₁):P₂:=
 ∑z∈T,(Lagrange.basis T id z).map C*C (a z)
theorem uBAh (T:Finset K) (a:K->P₁):
 (pack73 T a).natDegree<=T.card-1:=by
 unfold pack73
 apply natDegree_sum_le_of_forall_le
 intro z hz
 apply natDegree_mul_le.trans
 rw[natDegree_C,add_zero]
 exact natDegree_map_le.trans ((Lagrange.natDegree_basis Function.injective_id.injOn hz).le)
theorem uCeZ {T:Finset K} {a:K->P₁} {d:ℕ} (ha:∀z∈T,(a z).natDegree<=d):
 ukr (pack73 T a) d:=by
 intro j
 rw[pack73,finsetSum_coeff]
 apply natDegree_sum_le_of_forall_le
 intro z hz
 rw[coeff_mul_C,coeff_map]
 exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact ha _ hz)
theorem uBAi (T:Finset K) (a:K->P₁) (x:K):
 (pack73 T a).eval (C x)=∑ z∈T,C ((Lagrange.basis T id z).eval x)*a z:=by
 simp only[pack73,eval_finsetSum,eval_mul,eval_map,eval₂_at_apply,eval_C]
theorem uCeY {T:Finset K} {A:P₂} {D:P₁} (shape:A.natDegree<T.card)
 (val:∀z∈T,D∣A.eval (C z)):C D∣A:=by
 let J:=fun x:K=>A.eval (C x)
 have eq:A=pack73 T J:=by
  apply eq_of_natDegree_lt_card_of_eval_eq A _ (f:=fun z:T=>C z.val)
   (fun _ _ h=>Subtype.ext (C_injective h))
  ·intro z
   rw[uBAi,Finset.sum_eq_single_of_mem z.val z.property]
   ·have e:=Lagrange.eval_basis_self (v:=id) Function.injective_id.injOn z.property
    simp only[id_eq] at e
    rw[e,map_one,one_mul]
   ·intro w hw n
    have e:=Lagrange.eval_basis_of_ne (v:=id) n z.property
    simp only[id_eq] at e
    rw[e,map_zero,zero_mul]
  rw[Fintype.card_coe]
  have:=uBAh T J
  omega
 rw[eq,pack73]
 apply Finset.dvd_sum
 exact fun z hz=>dvd_mul_of_dvd_right (_root_.map_dvd C (val _ hz)) _
def ueG (S:Finset K) (m:ℕ) (u:K->K[X]):Prop:=
 ∀ n:ℕ,∃ p:K[X],p.natDegree<=m/\∀z∈S,(u z).coeff n=p.eval z
namespace ueG
variable {u v:K-> K[X]} {i j:ℕ}
theorem uAjW {S:Finset K} (hu:ueG S i u) {T:Finset K} (sub:T⊆S) (many:i< T.card)
 (t:K) (ht:t∈S):
 u t=∑ z∈T,C ((Lagrange.basis T id z).eval t)*(u z):=by
 apply Polynomial.ext
 intro n
 obtain ⟨p,pd,pe⟩:=hu n
 have intp:=Lagrange.eq_interpolate (s:=T) (v:=id) (f:=p)
  (Function.injective_id.injOn) ((degree_le_natDegree).trans_lt (by exact_mod_cast pd.trans_lt many))
 have h:=congrArg (fun p:K[X]=> p.eval t) intp
 simp only[Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,id_eq] at h
 simp only[finsetSum_coeff,coeff_C_mul,pe t ht]
 rw[h]
 exact Finset.sum_congr rfl fun z hz=> by rw[pe z (sub hz),mul_comm]
end ueG
theorem uAjQ {S:Finset K} (hs:85<=S.card) {a:K->P₁} {H:P₁} (hn:H≠0)
 (pa:ueG S 84 (fun z=>H*a z)) {m:ℕ} (bd:∀z∈S,(a z).natDegree<=m) (nz:∀z∈S,a z≠0):
 ∃A:P₂,A≠0/\ukr A m/\A.natDegree<=84/\∀z∈S,A.eval (C z)=a z:=by
 obtain ⟨T,ts,tc⟩:=Finset.exists_subset_card_eq hs
 have f:∀z∈S,(pack73 T a).eval (C z)=a z:=by
  intro z hz
  apply mul_left_cancel₀ hn
  rw[uBAi,Finset.mul_sum]
  refine Eq.trans ?_ (pa.uAjW ts (by omega) z hz).symm
  exact Finset.sum_congr rfl fun w hw=>by ring
 have h:=uBAh T a
 refine ⟨pack73 T a,?_,uCeZ (fun _ hz=>bd _ (ts hz)),by omega,f⟩
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0<S.card)
 intro e
 have:=f z hz
 rw[e,eval_zero] at this
 exact nz z hz this.symm
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 900000
set_option maxRecDepth 6200
noncomputable section
theorem uCIC {D R g F:P₁} (gx:EuclideanDomain.gcd D (D.derivative^2)*F^12∣R)
 (eq:g^2*F^11∣D*R) (rn:R≠0) (dn:D≠0) (gn:g≠0):g.natDegree+11*F.natDegree<=R.natDegree:=by
 have gd:EuclideanDomain.gcd D (D.derivative^2)∣R:=dvd_of_mul_right_dvd gx
 have fn:F≠0:=by intro h;rw[h,zero_pow (by decide:(12:ℕ)≠0),mul_zero] at gx;exact rn (zero_dvd_iff.mp gx)
 let i:=algebraMap K (AlgebraicClosure K)
 let S:=(g.map i).roots.toFinset ∪ (F.map i).roots.toFinset
 have local74 (x:AlgebraicClosure K):v4 i x g+11*v4 i x F<=v4 i x R:=by
  have add:=vdvd i x rn gx
  have ng:=ne_zero_of_dvd_ne_zero rn gd
  rw[vmul i x ng (pow_ne_zero _ fn),vpow i x fn] at add
  have hF:=vnn i x F
  have hG:=vnn i x (EuclideanDomain.gcd D (D.derivative^2))
  have bound:=vdvd i x (mul_ne_zero dn rn) eq
  rw[vmul i x (pow_ne_zero _ gn) (pow_ne_zero _ fn),vpow i x gn,vpow i x fn,vmul i x dn rn] at bound
  have hn:=vnn i x R
  by_cases lo:v4 i x D<=1
  ·omega
  have many:At4 i x (D.derivative^2) (v4 i x D):=
   ((a4 i x D).deriv.pow 2).weaken (by norm_num;omega)
  have high:At4 i x (EuclideanDomain.gcd D (D.derivative^2)) (v4 i x D):=by
   rw[EuclideanDomain.gcd_eq_gcd_ab]
   exact ((a4 i x D).mul (a40 i x _)).weaken (by omega) |>.add
    ((many.mul (a40 i x _)).weaken (by omega))
  have le:=high ng
  omega
 have hs:=Finset.sum_le_sum (s:=S) (fun x _=>local74 x)
 rw[Finset.sum_add_distrib,<-Finset.mul_sum,vFull i g S Finset.subset_union_left,vFull i F S Finset.subset_union_right] at hs
 have:=vSum i R S
 omega
theorem uAmV (d t m w r g x y u v:ℕ)
 (dep:d<=4*m)
 (cap:m<=317345+21*t/100+t)
 (low:t<=11548)
 (vd:29*t<=r)
 (value:r+6291470<=d+16*(317345+21*t/100)+16*t)
 (short:w<=8*m-2097156)
 (small:g+11*t<=r)
 (big:d+r<=w+2*max x y)
 (dx:x<=g+u) (dy:y<=g+v)
 (ux:x<=d+4*m-2097157) (uy:y<=d+4*m-2097157):
  2*m+max x y<d/\m<max u v:=by
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 270000
set_option maxRecDepth 6200
noncomputable section
theorem uDa3 {S:Finset K} {q:ℕ} (hq:q=1\/q=2) (hs:100<=S.card)
 {a b:K->P₁} {H D d e u v g r t:P₁} (hn:H≠0)
 (pa:ueG S 84 a) (pb:ueG S 84 (fun z=>H*b z))
 {m:ℕ} (ad:∀z∈S,(a z).natDegree<=m) (bd:∀z∈S,(b z).natDegree<=m)
 (an:∀z∈S,a z≠0) (bn:∀z∈S,b z≠0)
 (lt:2*m+max u.natDegree v.natDegree<D.natDegree)
 (gn:g≠0) (tn:t≠0) (cop:IsCoprime r t) (ur:u=g*r) (vt:v=g*t)
 (row:∀z∈S,D∣a z*(d+(zc47 q z)^2*e)+b z*(u+zc47 q z*v)):
 r.natDegree<=m/\t.natDegree<=m:=by
 have paa:ueG S 84 (fun z=>1*a z):=by simpa using pa
 obtain ⟨A,na,ta,da,va⟩:=uAjQ (by omega:85<=S.card) one_ne_zero paa ad an
 obtain ⟨B,nb,tb,db,vb⟩:=uAjQ (by omega:85<=S.card) hn pb bd bn
 apply uC9L (D:=D) (d:=d) (e:=e) ta tb na nb (k:=q*2) (by omega) (le_max_left _ _) (le_max_right _ _) lt gn tn cop ur vt
 apply uCeY (T:=S)
 ·have x:((X:P₂)^(q*2)).natDegree=q*2:=by simp
  have xd:((X^(q*2):P₂)^2).natDegree=2*(q*2):=by rw[natDegree_pow,x]
  have l:(C d+(X^(q*2):P₂)^2*C e).natDegree<=8:=by
   apply (natDegree_add_le _ _).trans
   apply max_le (by simp)
   apply natDegree_mul_le.trans
   rw[xd,natDegree_C];omega
  have r:(C v*(X^(q*2):P₂)+C u).natDegree<=4:=by
   apply (natDegree_add_le _ _).trans
   apply max_le _ (by simp)
   apply natDegree_mul_le.trans
   rw[x,natDegree_C];omega
  apply lt_of_le_of_lt (natDegree_add_le _ _)
  apply max_lt
  ·exact lt_of_le_of_lt natDegree_mul_le (by omega)
  ·exact lt_of_le_of_lt natDegree_mul_le (by omega)
 ·intro z hz
  simp only[eval_add,eval_mul,eval_C,eval_pow,eval_X,va z hz,vb z hz]
  rw[show (C z:P₁)^(q*2)=zc47 q z by rw[pow_mul,<-map_pow,zc47],mul_comm v,add_comm _ u]
  exact row z hz
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.ubr.udK
section UnitPackOfFourthVAB47
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
private theorem mix_dvd {D L A B:K[X]} (a:D∣A*L) (b:D∣B*L):
 D∣EuclideanDomain.gcd A B*L:=by
 rw[EuclideanDomain.gcd_eq_gcd_ab,add_mul,mul_right_comm A,mul_right_comm B]
 exact dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_left b _)
private theorem uASM {D M:K[X]} (h:D∣M^2*D.derivative):D∣M*D.derivative:=by
 obtain ⟨a,e⟩:=h
 have h:=congrArg derivative e
 rw[derivative_mul,uc9,ukK,zero_mul,mul_zero,zero_add,derivative_mul] at h
 have d:D∣D.derivative*a:=by
  exact ⟨-a.derivative,by rw[mul_neg];exact eq_neg_of_add_eq_zero_left h.symm⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow,sq D,sq D.derivative,<-mul_assoc,e,mul_assoc,mul_comm a]
 exact mul_dvd_mul_left _ d
private theorem lift64 {D G L x A B:K[X]} (h:D∣G*L) (xg:x∣G)
 (e:L=x^9*(D.derivative*A+D*B)):D*x^9∣G*L:=by
 obtain ⟨u,rfl⟩:=xg
 rw[e,mul_add,mul_add] at h ⊢
 have d:D∣x*u*(x^9*(D.derivative*A)):=by
  exact (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right D B) _) _)).mp h
 have t:D∣x*u*A*D.derivative:=by
  apply uASM
  apply uASM
  apply uASM
  apply uASM
  exact d.trans ⟨x^6*u^15*A^15,by ring⟩
 apply dvd_add
 ·convert mul_dvd_mul t (dvd_refl (x^9)) using 1
  ring
 exact ⟨x*u*B,by ring⟩
theorem charge (root:s.Initial52) (large:14600<f.roots52.natDegree) (xh:f.roots52∣f.H) (i:Fin 2) (n:s.T i≠0) (L:K[X]) (h:s.D∣f.H*L)
 (d:s.D∣s.D.derivative^2*L)
 (eL:∃ A B:K[X],L=f.roots52^9*(s.D.derivative*A+s.D*B)) (bound:L.natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 326290 (317345+21*f.roots52.natDegree/100))):L=0:=by
 let G:=EuclideanDomain.gcd f.H (EuclideanDomain.gcd s.D (s.D.derivative^2))
 have g:s.D∣G*L:=mix_dvd h (mix_dvd (dvd_mul_right _ _) d)
 have xg:f.roots52∣G:=by
  have xd:f.roots52∣s.D:=(dvd_pow_self _ (by decide:(6:ℕ)≠0)).trans root.triple52
  have xd':f.roots52∣s.D.derivative:=by
   obtain ⟨u,hu⟩:=root.triple52
   have sq:(f.roots52^6).derivative=0:=by
    rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
   rw[hu,derivative_mul,sq,zero_mul,zero_add]
   exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _
  exact EuclideanDomain.dvd_gcd xh (EuclideanDomain.dvd_gcd xd (dvd_pow xd' (by decide)))
 have gs:Squarefree G:=f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
 have ge:G∣EuclideanDomain.gcd s.D (s.D.derivative^2):=EuclideanDomain.gcd_dvd_right _ _
 have gD:G∣s.D:=ge.trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣s.D.derivative:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp
  (ge.trans (EuclideanDomain.gcd_dvd_right _ _))
 have gt:G∣s.T i:=by
  rw[T,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left gD _)
 obtain ⟨r,e⟩:=(uiP _).mp (s.T_flat i)
 have gr:G∣r:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp (e ▸ gt)
 have rn:r≠0:=by intro b;rw[e,b,zero_pow (by decide:2≠0)] at n;exact n rfl
 by_contra ln
 have rt:=s.uAor root i
 have rr:f.roots52^6∣r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e]
  exact rt
 obtain ⟨w,rwq⟩:=rr
 have nw:f.roots52^6*w≠0:=rwq ▸ rn
 have wn:=right_ne_zero_of_mul nw
 have fn:f.roots52≠0:=by
  intro z
  apply nw
  rw[z,zero_pow (by decide:(6:ℕ)≠0),zero_mul]
 have gv:G∣f.roots52*w:=by
  apply (gs.dvd_pow_iff_dvd (by decide:6≠0)).mp
  rw[mul_pow]
  exact gr.trans (by rw[rwq];exact mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 obtain ⟨A,B,ab⟩:=eL
 have b:=natDegree_le_of_dvd ((lift64 g xg ab).trans (mul_dvd_mul_right gv L)) (mul_ne_zero (mul_ne_zero fn wn) ln)
 rw[natDegree_mul (mul_ne_zero fn wn) ln,natDegree_mul fn wn,natDegree_mul s.dn (pow_ne_zero _ fn),natDegree_pow] at b
 have rd:=congrArg natDegree rwq
 rw[natDegree_mul (pow_ne_zero _ fn) wn,natDegree_pow] at rd
 have t:=s.u9s root i n
 rw[e,natDegree_pow] at t
 have:=root.local52
 have:=f.hu
 omega
end
section
private theorem raw_single {a b D u v X₃:K[X]}
 (e:X₃=(D*u).derivative) (d:D∣a*v+b*u):
 D∣b*X₃+a*D.derivative*v:=by
 obtain ⟨r,h⟩:=d
 refine ⟨b*u.derivative+D.derivative*r,?_⟩
 rw[e,derivative_mul]
 linear_combination D.derivative*h
private theorem raw_move {D L r R a A H u v:K[X]} (k:K[X])
 (cop:IsCoprime D (r*R))
 (h:H*u^2+D*v=0)
 (d:D∣L*(r*R)+a*A*D.derivative*v)
 (m:D∣k*u^2):
 D∣k*L:=by
 have E:=congrArg derivative h
 rw[derivative_add,derivative_mul,uc9,mul_zero,add_zero,derivative_mul,
  derivative_zero] at E
 obtain ⟨x,xe⟩:=d
 obtain ⟨y,ye⟩:=m
 apply cop.dvd_of_dvd_mul_right
 refine ⟨k*x+k*a*A*v.derivative+a*A*H.derivative*y,?_⟩
 linear_combination k*xe-k*a*A*E+a*A*H.derivative*ye
theorem raw_pair {a b A B D H u v U V X₁ X₂ r R:K[X]}
 (eu:X₁=(D*u).derivative) (eU:X₂=(D*U).derivative)
 (du:D∣a*v+b*u) (dU:D∣A*V+B*U)
 (t:X₁*R=X₂*r)
 (w:(H*u^2+D*v)*R^2=(H*U^2+D*V)*r^2)
 (cr:IsCoprime D r) (cR:IsCoprime D R):
 D∣H*(b*A*X₂+B*a*X₁)/\D∣D.derivative^2*(b*A*X₂+B*a*X₁):=by
 let L:=b*A*X₂+B*a*X₁
 let x:=u*R+U*r
 let y:=v*R^2+V*r^2
 have h:H*x^2+D*y=0:=by
  unfold x y
  rw[add_pow_char _ _ 2]
  linear_combination w+(H*U^2+D*V)*r^2*CharTwo.two_eq_zero (R:=K[X])
 have d:D∣L*(r*R)+a*A*D.derivative*y:=by
  obtain ⟨l,e⟩:=raw_single eu du
  obtain ⟨m,e'⟩:=raw_single eU dU
  refine ⟨A*R^2*l+a*r^2*m,?_⟩
  unfold L y
  linear_combination A*R^2*e+a*r^2*e'+(B*a*r-b*A*R)*t
 have hx:D∣H*x^2:=⟨-y,by linear_combination h⟩
 have tx:D∣D.derivative*x:=by
  refine ⟨-(u.derivative*R+U.derivative*r),?_⟩
  rw[eu,eU,derivative_mul,derivative_mul] at t
  unfold x
  linear_combination t+(D.derivative*U+D*U.derivative)*r*CharTwo.two_eq_zero (R:=K[X])
 have dx:D∣D.derivative^2*x^2:=by
  rw[<-mul_pow]
  exact dvd_pow tx (by decide)
 exact ⟨raw_move H (cr.mul_right cR) h d hx,raw_move _ (cr.mul_right cR) h d dx⟩
end
section
theorem split_pair {A B:K[X]} (n:A≠0\/B≠0):
 ∃ g r t:K[X],g≠0/\IsCoprime r t/\A=g*r/\B=g*t:=by
 let g:=EuclideanDomain.gcd A B
 have ga:g∣A:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣B:=EuclideanDomain.gcd_dvd_right _ _
 have gn:g≠0:=by
  intro e
  rw[e,zero_dvd_iff] at ga gb
  exact n.elim (fun h=> h ga) (fun h=> h gb)
 obtain ⟨r,re⟩:=ga
 obtain ⟨t,te⟩:=gb
 refine ⟨g,r,t,gn,?_,re,te⟩
 refine ⟨EuclideanDomain.gcdA A B,EuclideanDomain.gcdB A B,?_⟩
 apply mul_left_cancel₀ gn
 have h:g=A*EuclideanDomain.gcdA A B+B*EuclideanDomain.gcdB A B:=
  EuclideanDomain.gcd_eq_gcd_ab _ _
 calc
  _=g*r*EuclideanDomain.gcdA A B+g*t*EuclideanDomain.gcdB A B:=by ring
  _=_:=by rw[<-re,<-te,<-h,mul_one]
theorem uAcl {r t:K[X]} (cop:IsCoprime r t)
 {x y:K[X]} (h:IsUnit (x-y)):IsCoprime (r+x*t) (r+y*t):=by
 let g:=EuclideanDomain.gcd (r+x*t) (r+y*t)
 have ga:g∣r+x*t:=EuclideanDomain.gcd_dvd_left _ _
 have gb:g∣r+y*t:=EuclideanDomain.gcd_dvd_right _ _
 have gt:g∣t:=by
  have d:g∣(x-y)*t:=by
   rw[show (x-y)*t=(r+x*t)-(r+y*t) by ring]
   exact dvd_sub ga gb
  exact d.trans (by
   obtain ⟨a,e⟩:=h.exists_right_inv
   exact ⟨a,by rw[mul_right_comm,e,one_mul]⟩)
 have gr:g∣r:=by
  simpa only [add_sub_cancel_right] using dvd_sub ga (dvd_mul_of_dvd_right gt x)
 exact EuclideanDomain.gcd_isUnit_iff.mp (cop.isUnit_of_dvd' gr gt)
theorem uAUG {D r t:K[X]} (dn:D≠0) (cop:IsCoprime r t)
 (hq:q=1\/q=2) (S:Finset K):
 ∃ U⊆S,S.card<=U.card+D.natDegree/\∀ z∈U,IsCoprime D (r+zc47 q z*t):=by
 classical
 let F:K->K[X]:=fun z=> r+zc47 q z*t
 let G:K->K[X]:=fun z=> EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1<=(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=> gD z)
  intro z _ y _ h
  exact IsCoprime.mono (gF z) (gF y) (uAcl cop (uoh hq h))
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=> nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=> b (Finset.mem_filter.mpr ⟨a,h⟩)
theorem uCMK {D r t:K[X]} (dn:D≠0) (cop:IsCoprime r t)
 (hq:q=1\/q=2) (S:Finset K):
 ∃ U⊆S,S.card<=U.card+D.natDegree/\∀ z∈U,IsCoprime D (r+(zc47 q z)^2*t):=by
 classical
 let F:K->K[X]:=fun z=> r+(zc47 q z)^2*t
 let G:K->K[X]:=fun z=> EuclideanDomain.gcd D (F z)
 let E:=S.filter fun z=> ¬IsCoprime D (F z)
 have gD (z:K):G z∣D:=EuclideanDomain.gcd_dvd_left _ _
 have gF (z:K):G z∣F z:=EuclideanDomain.gcd_dvd_right _ _
 have nz (z:K):G z≠0:=by
  intro e
  have:=gD z
  rw[e] at this
  exact dn (zero_dvd_iff.mp this)
 have pos (z:K) (hz:z∈E):1<=(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣D:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _=> gD z)
  intro z _ y _ h
  have unit:IsUnit ((zc47 q z)^2-(zc47 q y)^2):=by
   have eq:(zc47 q z-zc47 q y)^2=(zc47 q z)^2-(zc47 q y)^2:=by
    simpa using (sub_pow_char_pow (zc47 q z) (zc47 q y) 1:_^(2^1:ℕ)=_)
   rw[<-eq]
   exact (uoh hq h).pow 2
  exact IsCoprime.mono (gF z) (gF y) (uAcl cop unit)
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _=> nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨a,b⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun h=> b (Finset.mem_filter.mpr ⟨a,h⟩)
end
section
def tz (z:K):=part s.T (zc47 q z)
def wz (z:K):=part s.W (zc47 q z ^2)
def uz (z:K):=part s.u (zc47 q z)
def vz (z:K):=part s.v (zc47 q z ^2)
theorem tz_eq (z:K):s.tz z=(s.D*s.uz z).derivative:=by
 rw[tz,uz,part,part,T,T,mul_add,mul_left_comm s.D (zc47 q z),
  derivative_add,derivative_mul (f:=zc47 q z),zc47,uc9,zero_mul,zero_add]
theorem wz_eq (z:K):s.wz z=f.H*(s.uz z)^2+s.D*s.vz z:=by
 rw[wz,uz,vz,part,part,part,W,W,add_pow_char _ _ 2]
 ring
theorem vz_dvd (z:K) (hz:z∈S):
 s.D∣f.a z*s.vz z+f.b z*s.uz z:=by
 rw[vz,uz,zc47,<-pow_mul]
 exact (s.eq_row z hz).2
theorem wz_pair (wp:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2) (z y:K):s.wz z*(s.tz y)^2=s.wz y*(s.tz z)^2:=by
 unfold wz tz part
 rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
 linear_combination ((zc47 q y)^2-(zc47 q z)^2)*wp
theorem tz_degree (root:s.Initial52) (i:Fin 2) (n:s.T i≠0) (z:K):
 (s.tz z).natDegree+2097157<=s.D.natDegree+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree:=by
 have t:=s.u9s root i n
 have d (k:Fin 2):(s.T k).natDegree<=s.D.natDegree+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree-2097157:=by
  by_cases h:s.T k=0
  ·simp[h]
  have:=s.u9s root k h
  omega
 have h:(s.tz z).natDegree<=s.D.natDegree+4*(min 326290 (317345+21*f.roots52.natDegree/100))+4*f.roots52.natDegree-2097157:=part_deg d (z^q) 2
 omega
section
local notation "P₁" => Polynomial BinaryIRSProfile.Field
local notation "P₂" => Polynomial (Polynomial BinaryIRSProfile.Field)
theorem uBSq (root:s.Initial52) (hq:q=1\/q=2) (hs:100<=S.card)
 (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
 (bn:∀z∈S,f.b z≠0):s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2:=by
 by_contra bad
 obtain ⟨R,rn,eq,vd,gd,_b,hi,low⟩:=(s.uDHb root 0 1).resolve_left bad
 have someT:s.T 0≠0\/s.T 1≠0:=by
  by_contra! h
  apply bad
  simp[h.1,h.2]
 obtain ⟨g,r,t,gn,cop,ur,vt⟩:=split_pair someT
 have wr (k:Fin 2):f.roots52^11∣s.W k:=by
  unfold W
  apply dvd_add
  ·have twelve:=pow_dvd_pow_of_dvd (root.uroot53 k) 2
   rw[<-pow_mul] at twelve
   exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:(11:ℕ)<=6*2)).trans twelve) _
  ·rw[show f.roots52^11=f.roots52^6*f.roots52^5 by ring]
   exact mul_dvd_mul root.triple52 (root.vroot64 k)
 have grd:g^2*f.roots52^11∣s.D*R:=by
  rw[<-eq,ur,vt,mul_pow,mul_pow,mul_comm (g^2)]
  exact dvd_add (mul_dvd_mul (wr 0) (dvd_mul_right _ _)) (mul_dvd_mul (wr 1) (dvd_mul_right _ _))
 have small:=uCIC gd grd rn s.dn gn
 let m:=min 326290 (317345+21*f.roots52.natDegree/100)+f.roots52.natDegree
 have dep:s.D.natDegree<=4*m:=by
  have:=root.local52
  have:=f.hu
  unfold m
  omega
 have cap:m<=317345+21*f.roots52.natDegree/100+f.roots52.natDegree:=Nat.add_le_add_right (min_le_right _ _) _
 have rv:=natDegree_le_of_dvd vd rn
 rw[natDegree_pow] at rv
 have td (k:Fin 2):(s.T k).natDegree<=s.D.natDegree+4*m-2097157:=by
  by_cases z:s.T k=0
  ·simp[z]
  have:=s.u9s root k z
  unfold m
  omega
 have big:s.D.natDegree+R.natDegree<=8*m-2097156+2*max (s.T 0).natDegree (s.T 1).natDegree:=by
  rw[<-natDegree_mul s.dn rn,<-eq]
  have h (i j:Fin 2):(s.W i*(s.T j)^2).natDegree<=8*m-2097156+2*(s.T j).natDegree:=by
   apply natDegree_mul_le.trans
   rw[natDegree_pow]
   unfold m
   have:=s.uAow root i
   omega
  apply (natDegree_add_le _ _).trans
  have:=h 0 1
  have:=h 1 0
  omega
 have dx:(s.T 0).natDegree<=g.natDegree+r.natDegree:=by rw[ur];exact natDegree_mul_le
 have dy:(s.T 1).natDegree<=g.natDegree+t.natDegree:=by rw[vt];exact natDegree_mul_le
 obtain ⟨lt,im⟩:=uAmV _ _ _ _ _ _ _ _ _ _ dep cap low rv hi (le_refl _) small big dx dy (td 0) (td 1)
 have tn:t≠0:=by
  intro z
  rw[z,natDegree_zero] at im
  rw[z] at cop
  have uu:=cop.isUnit_of_dvd (dvd_zero _)
  have dd:=natDegree_le_of_dvd (uu.dvd:r∣(1:P₁)) one_ne_zero
  rw[natDegree_one] at dd
  omega
 have ad (z:K) (hz:z∈S):(f.a z).natDegree<=m:=(f.rootRows52 z hz).2.2.1
 have bd (z:K) (hz:z∈S):(f.b z).natDegree<=m:=(f.rootRows52 z hz).2.2.2
 have rel (z:K) (hz:z∈S):s.D∣f.a z*(s.D.derivative*s.v 0+(zc47 q z)^2*(s.D.derivative*s.v 1))+
  f.b z*(s.T 0+zc47 q z*s.T 1):=by
  obtain ⟨l,h⟩:=s.vz_dvd z hz
  refine ⟨f.b z*(s.uz z).derivative+s.D.derivative*l,?_⟩
  have e:=s.tz_eq z
  rw[derivative_mul] at e
  unfold tz part at e
  unfold vz part at h
  linear_combination s.D.derivative*h+f.b z*e
 obtain ⟨x,y⟩:=uDa3 hq hs f.hn pa pb ad bd f.an bn lt gn tn cop ur vt rel
 exact not_lt_of_ge (max_le x y) im
noncomputable def uAH7:=EuclideanDomain.gcd f.H (EuclideanDomain.gcd s.D (s.D.derivative^2))
theorem uDQH (root:s.Initial52) (i:Fin 2) (n:s.T i≠0)
 (low:f.roots52.natDegree<=14600):s.uAH7≠0/\s.uAH7.natDegree<=220802:=by
 let G:=s.uAH7
 have gs:Squarefree G:=f.hs.squarefree_of_dvd (EuclideanDomain.gcd_dvd_left _ _)
 have ge:G∣EuclideanDomain.gcd s.D (s.D.derivative^2):=EuclideanDomain.gcd_dvd_right _ _
 have gD:G∣s.D:=ge.trans (EuclideanDomain.gcd_dvd_left _ _)
 have gd:G∣s.D.derivative:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp
  (ge.trans (EuclideanDomain.gcd_dvd_right _ _))
 have gt:G∣s.T i:=by
  rw[T,derivative_mul]
  exact dvd_add (dvd_mul_of_dvd_left gd _) (dvd_mul_of_dvd_left gD _)
 obtain ⟨r,e⟩:=(uiP _).mp (s.T_flat i)
 have gr:G∣r:=(gs.dvd_pow_iff_dvd (by decide:2≠0)).mp (e ▸ gt)
 have rn:r≠0:=by intro b;rw[e,b,zero_pow (by decide:2≠0)] at n;exact n rfl
 have rt:=s.uAor root i
 have rr:f.roots52^6∣r:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e]
  exact rt
 obtain ⟨w,rwq⟩:=rr
 have nw:f.roots52^6*w≠0:=rwq ▸ rn
 have wn:=right_ne_zero_of_mul nw
 have fn:f.roots52≠0:=by
  intro z
  apply nw
  rw[z,zero_pow (by decide:(6:ℕ)≠0),zero_mul]
 have gv:G∣f.roots52*w:=by
  apply (gs.dvd_pow_iff_dvd (by decide:6≠0)).mp
  rw[mul_pow]
  exact gr.trans (by rw[rwq];exact mul_dvd_mul_left _ (dvd_pow_self _ (by decide)))
 have gg:=natDegree_le_of_dvd gv (mul_ne_zero fn wn)
 rw[natDegree_mul fn wn] at gg
 have rd:=congrArg natDegree rwq
 rw[natDegree_mul (pow_ne_zero _ fn) wn,natDegree_pow] at rd
 have td:=s.u9s root i n
 rw[e,natDegree_pow] at td
 have:=root.local52
 have:=f.hu
 exact ⟨ne_zero_of_dvd_ne_zero s.dn gD,by change G.natDegree<=220802;omega⟩
noncomputable def pair73 (z y:K):=f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z
theorem uBAo (root:s.Initial52) (i:Fin 2) (n:s.T i≠0)
 (low:f.roots52.natDegree<=14600) (z y:K) (hz:z∈S) (hy:y∈S):
 (s.pair73 z y).natDegree+2097157<=s.D.natDegree+6*327711+(f.roots52^6).natDegree/2:=by
 have cap:(f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 326290 (317345+21*f.roots52.natDegree/100)):=by
  have d (a b:K) (ha:a∈S) (hb:b∈S):
   (f.b a*f.a b*s.tz b).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 326290 (317345+21*f.roots52.natDegree/100)):=by
   have m:=natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (f.rootRows52 _ ha).2.2.2 (f.rootRows52 _ hb).2.2.1))
    (le_refl (s.tz b).natDegree))
   have:=s.tz_degree root i n b
   omega
  have u:=d z y hz hy
  have v:=d y z hy hz
  have b:=natDegree_add_le (f.b z*f.a y*s.tz y) (f.b y*f.a z*s.tz z)
  omega
 unfold pair73
 rw[natDegree_pow]
 omega
theorem uDQG (z y:K) (hz:z∈S) (hy:y∈S) {g r R:K[X]}
 (wp:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2)
 (gn:g≠0) (tr:s.tz z=g*r) (tR:s.tz y=g*R)
 (cr:IsCoprime s.D r) (cR:IsCoprime s.D R):
 s.D∣s.uAH7*s.pair73 z y:=by
 have wz:s.wz z*(s.tz y)^2=s.wz y*(s.tz z)^2:=by
  unfold wz tz part
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2]
  linear_combination ((zc47 q y)^2-(zc47 q z)^2)*wp
 have wt:(f.H*(s.uz z)^2+s.D*s.vz z)*R^2=(f.H*(s.uz y)^2+s.D*s.vz y)*r^2:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 gn)
  rw[<-s.wz_eq,<-s.wz_eq,mul_assoc,mul_assoc,mul_comm (R^2),mul_comm (r^2),
   <-mul_pow,<-mul_pow,<-tr,<-tR]
  exact wz
 have p:=raw_pair (s.tz_eq z) (s.tz_eq y) (s.vz_dvd z hz) (s.vz_dvd y hy)
  (show s.tz z*R=s.tz y*r by rw[tr,tR];ring) wt cr cR
 exact mix_dvd p.1 (mix_dvd (dvd_mul_right _ _) p.2)
theorem rise73 {g r t:K[X]} (gn:g≠0) (e:s.T 0=g*r) (h:s.T 1=g*t)
 (wp:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2):
 s.D∣s.D.derivative*(r*s.u 1+t*s.u 0)/\
 f.H*(r*s.u 1+t*s.u 0)^2+s.D*(s.v 0*t^2+s.v 1*r^2)=0:=by
 constructor
 ·have d:s.T 0*t=s.T 1*r:=by rw[e,h];ring
  rw[T,T,derivative_mul,derivative_mul] at d
  refine ⟨-((s.u 0).derivative*t+(s.u 1).derivative*r),?_⟩
  linear_combination d+((s.D.derivative*s.u 1+s.D*(s.u 1).derivative)*r)*CharTwo.two_eq_zero (R:=K[X])
 ·rw[e,h,mul_pow,mul_pow] at wp
  have w:s.W 0*t^2=s.W 1*r^2:=by
   apply mul_left_cancel₀ (pow_ne_zero 2 gn)
   linear_combination wp
  unfold W at w
  rw[add_pow_char _ _ 2]
  linear_combination w+((f.H*(s.u 1)^2+s.D*s.v 1)*r^2)*CharTwo.two_eq_zero (R:=K[X])
theorem uBAp (root:s.Initial52) {g r t:K[X]} (tr:∀z,s.tz z=g*line73 r t q z)
 (z y:K) (hz:z∈S) (hy:y∈S):
 s.D*f.roots52^6∣s.pair73 z y*(line73 r t q z*line73 r t q y)+
  f.a z*f.a y*(s.D.derivative*(s.v 0*t^2+s.v 1*r^2))*gap73 q z y:=by
 have ep {p:K[X]} (hp:f.roots52^6∣p):f.roots52^6∣p.derivative:=by
  obtain ⟨w,rfl⟩:=hp
  rw[derivative_mul,show (f.roots52^6).derivative=0 by
   rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9],zero_mul,zero_add]
  exact dvd_mul_right _ _
 have du (a:K):f.roots52^6∣(s.uz a).derivative:=
  ep (dvd_add (root.uroot53 0) (dvd_mul_of_dvd_right (root.uroot53 1) _))
 exact uCdK (s.tz_eq z) (s.tz_eq y) (v:=s.v 0) (w:=s.v 1) (z:=zc47 q z) (y:=zc47 q y)
  (s.vz_dvd z hz) (s.vz_dvd y hy) (tr z) (tr y) (ep root.triple52) (du z) (du y)
private theorem uATf (q:ℕ) (z y:K):(gap73 q z y).natDegree=0:=by
 unfold gap73
 have h:=natDegree_add_le ((zc47 q z)^2) ((zc47 q y)^2)
 rw[natDegree_pow,natDegree_pow,upZ,upZ] at h
 omega
theorem uAEY (root:s.Initial52) (i:Fin 2) (n:s.T i≠0)
 (low:f.roots52.natDegree<=14600) (wp:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2)
 {g r t:K[X]} (gn:g≠0) (tr:∀z,s.tz z=g*line73 r t q z)
 {U:Finset K} (sub:U⊆S) (cr:∀z∈U,IsCoprime s.D (line73 r t q z))
 (z:K) (hz:z∈U) (y:K) (hy:y∈U) (x:K) (hx:x∈U) (w:K) (hw:w∈U):
 uoR f.a f.b r t q z y*uoR f.a f.b r t q x w*(gap73 q z x*gap73 q y w)=
 uoR f.a f.b r t q z x*uoR f.a f.b r t q y w*(gap73 q z y*gap73 q x w):=by
 have dvd (a b:K) (ha:a∈U) (hb:b∈U):s.D∣s.uAH7*s.pair73 a b:=
  s.uDQG a b (sub ha) (sub hb) wp gn (tr a) (tr b) (cr a ha) (cr b hb)
 have rel (a b:K) (ha:a∈U) (hb:b∈U):=s.uBAp root tr a b (sub ha) (sub hb)
 have small (a b:K) (ha:a∈U) (hb:b∈U):=s.uBAo root i n low a b (sub ha) (sub hb)
 obtain ⟨fn,fd⟩:=s.uDQH root i n low
 have h:=uCGO (rel z y hz hy) (rel x w hx hw) (rel z x hz hx) (rel y w hy hw)
  (dvd z y hz hy) (dvd x w hx hw) (dvd z x hz hx) (dvd y w hy hw)
  (cr z hz) (cr y hy) (cr x hx) (cr w hw) root.triple52 (ne_zero_of_dvd_ne_zero s.dn root.triple52) s.dn fn fd
  (small z y hz hy) (small x w hx hw) (small z x hz hx) (small y w hy hw)
  (uATf _ _ _) (uATf _ _ _) (uATf _ _ _) (uATf _ _ _)
 have rewrite (a b:K):s.pair73 a b=g*uoR f.a f.b r t q a b:=by
  rw[pair73,tr,tr,uoR];ring
 rw[rewrite,rewrite,rewrite,rewrite] at h
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination h
theorem uCV7 (root:s.Initial52) (hq:q=1\/q=2) (hs:10000000000<=S.card)
 (i:Fin 2) (n:s.T i≠0) (low:f.roots52.natDegree<=14600) (wp:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2):
 ∃U⊆S,100000000<=U.card/\∃A B R:K[X],R≠0/\∀z∈U,f.a z*(A+C (z^q)^2*B)=f.b z*R:=by
 have someT:s.T 0≠0\/s.T 1≠0:=by
  fin_cases i
  ·exact Or.inl n
  ·exact Or.inr n
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair someT
 have tr (z:K):s.tz z=g*line73 r t q z:=by rw[tz,part,e,e',line73];ring
 obtain ⟨U,sub,large,cr⟩:=uAUG s.dn cop hq S
 obtain ⟨V,vs,size,pr⟩:=uBCT U f.a s.D s.dn
 have hd:=s.dd
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0<V.card)
 have yn:s.tz y≠0:=by
  rw[tr]
  apply mul_ne_zero gn
  intro h
  have d:=cr y (vs hy)
  change IsCoprime s.D (line73 r t q y) at d
  rw[h] at d
  have a:=d.isUnit_of_dvd (dvd_zero _)
  have b:=natDegree_le_of_dvd (a.dvd:s.D∣(1:K[X])) one_ne_zero
  rw[natDegree_one] at b
  have:=s.T_deg i n
  omega
 refine ⟨V,vs.trans sub,by omega,f.b y*s.T 0,f.b y*s.T 1,f.a y*s.tz y,
  mul_ne_zero (f.an _ (sub (vs hy))) yn,?_⟩
 intro z hz
 have rows (k:K) (hk:k∈U):s.D∣f.a k*(s.v 0+(zc47 q k)^2*s.v 1)+f.b k*line73 (s.u 0) (s.u 1) q k:=
  s.vz_dvd _ (sub hk)
 obtain ⟨d,h⟩:=s.rise73 gn e e' wp
 have cross:=s.uAEY root i n low wp gn tr sub cr
 have dvd:s.D∣s.pair73 z y:=uAeT s.dn hq rows d h cross (cr z (vs hz)) (cr y (vs hy))
  (fun p a b=>pr p a b z hz) ((dvd_mul_right s.D _).trans (s.uBAp root tr z y (sub (vs hz)) (sub (vs hy))))
 have zero:s.pair73 z y=0:=by
  by_contra bad
  have:=natDegree_le_of_dvd dvd bad
  have small:=s.uBAo root i n low z y (sub (vs hz)) (sub (vs hy))
  rw[natDegree_pow] at small
  omega
 have w:=(eq_neg_of_add_eq_zero_left (show f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z=0 from zero)).trans (CharTwo.neg_eq _)
 unfold tz part zc47 at w ⊢
 linear_combination -w
end
theorem uCei (root:s.Initial52) (large:14600<f.roots52.natDegree) (wp:s.W 0*(s.T 1)^2=s.W 1*(s.T 0)^2) (i:Fin 2) (n:s.T i≠0)
 (z y:K) (hz:z∈S) (hy:y∈S) {g r R:K[X]}
 (gn:g≠0) (tr:s.tz z=g*r) (tR:s.tz y=g*R)
 (cr:IsCoprime s.D r) (cR:IsCoprime s.D R):
 f.b z*f.a y*s.tz y=f.b y*f.a z*s.tz z:=by
 have wt:(f.H*(s.uz z)^2+s.D*s.vz z)*R^2=(f.H*(s.uz y)^2+s.D*s.vz y)*r^2:=by
  apply mul_right_cancel₀ (pow_ne_zero 2 gn)
  rw[<-s.wz_eq,<-s.wz_eq,mul_assoc,mul_assoc,mul_comm (R^2),mul_comm (r^2),
   <-mul_pow,<-mul_pow,<-tr,<-tR]
  exact s.wz_pair wp z y
 have p:=raw_pair (s.tz_eq z) (s.tz_eq y) (s.vz_dvd z hz) (s.vz_dvd y hy)
  (show s.tz z*R=s.tz y*r by rw[tr,tR];ring) wt cr cR
 have cap:(f.b z*f.a y*s.tz y+f.b y*f.a z*s.tz z).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 326290 (317345+21*f.roots52.natDegree/100)):=by
  have d (a b:K) (ha:a∈S) (hb:b∈S):
   (f.b a*f.a b*s.tz b).natDegree+2097157<=s.D.natDegree+6*f.roots52.natDegree+6*(min 326290 (317345+21*f.roots52.natDegree/100)):=by
   have m:=natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (f.rootRows52 _ ha).2.2.2 (f.rootRows52 _ hb).2.2.1))
    (le_refl (s.tz b).natDegree))
   have:=s.tz_degree root i n b
   omega
  have u:=d z y hz hy
  have v:=d y z hy hz
  have b:=natDegree_add_le (f.b z*f.a y*s.tz y) (f.b y*f.a z*s.tz z)
  omega
 obtain ⟨a,ea⟩:f.roots52^3∣f.b z*f.a y:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 z hz).2.1 (f.rootRows52 y hy).1
 obtain ⟨b,eb⟩:f.roots52^3∣f.b y*f.a z:=by
  rw[pow_succ]
  exact mul_dvd_mul (f.rootRows52 y hy).2.1 (f.rootRows52 z hz).1
 refine (eq_neg_of_add_eq_zero_left (s.charge root large (f.rootsHigh64 z hz) i n _ p.1 p.2 ?_ cap)).trans (CharTwo.neg_eq _)
 have uz (k:K):f.roots52^6∣s.uz k:=by
  exact dvd_add (root.uroot53 0) (dvd_mul_of_dvd_right (root.uroot53 1) _)
 obtain ⟨c,ec⟩:=uz y
 obtain ⟨d,ed⟩:=uz z
 refine ⟨a*c+b*d,a*c.derivative+b*d.derivative,?_⟩
 rw[ea,eb,s.tz_eq,s.tz_eq,ec,ed]
 have ds:(f.roots52^6).derivative=0:=by
  rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
 simp only[derivative_mul,ds,zero_mul,zero_add]
 ring
end
end udK
end
section
def restrict {U:Finset K} (sub:U⊆S):ubr U q:=
 ⟨f.a,f.b,f.c,f.H,f.Y0,f.Y1,f.hn,f.hd,f.hu,f.hs,
  fun z hz=> f.an z (sub hz),fun z hz=> f.ad z (sub hz),
  fun z hz=> f.bd z (sub hz),fun z hz=> f.cd z (sub hz),
  fun z hz=> f.cf z (sub hz),fun z hz=> f.fit z (sub hz),fun z hz=> f.support z (sub hz),fun z hz=> f.noRoot z (sub hz),
  f.roots52,fun z hz=> f.rootRows52 z (sub hz),fun z hz=> f.support53 z (sub hz),fun z hz=> f.cf60 z (sub hz),fun z hz=>f.rootsHigh64 z (sub hz),fun z hz=>f.fit67 z (sub hz),fun z hz=>f.tight70 z (sub hz)⟩
namespace udK
variable {f} (s:f.udK)
theorem uCTA (root:s.Initial52) (hq:q=1\/q=2) (hs:10000000000<=S.card)
 (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
 (bn:∀z∈S,f.b z≠0)
 (i:Fin 2) (n:s.T i≠0):
 ∃ U:Finset K,∃ sub:U⊆S,100000000<=U.card/\(f.restrict sub).Linear:=by
 have wp:=s.uBSq root hq (by omega) pa pb bn
 by_cases low:f.roots52.natDegree<=14600
 ·obtain ⟨U,sub,sz,z⟩:=s.uCV7 root hq hs i n low wp
  exact ⟨U,sub,sz,z⟩
 have large73:14600<f.roots52.natDegree:=by omega
 have someT:s.T 0≠0\/s.T 1≠0:=by
  fin_cases i
  ·exact Or.inl n
  ·exact Or.inr n
 obtain ⟨g,r,t,gn,cop,e,e'⟩:=split_pair someT
 have tr (z:K):s.tz z=g*(r+zc47 q z*t):=by
  rw[tz,part,e,e'];ring
 obtain ⟨U,sub,large,cr⟩:=uAUG s.dn cop hq S
 have hd:=s.dd
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (by omega:0< U.card)
 have yn:s.tz y≠0:=by
  rw[tr]
  apply mul_ne_zero gn
  intro h
  have d:=cr y hy
  rw[h] at d
  have a:=d.isUnit_of_dvd (dvd_zero _)
  have b:=natDegree_le_of_dvd (a.dvd:s.D∣(1:K[X])) one_ne_zero
  rw[natDegree_one] at b
  have:=s.T_deg i n
  omega
 refine ⟨U,sub,by omega,f.b y*s.T 0,f.b y*s.T 1,f.a y*s.tz y,
  mul_ne_zero (f.an _ (sub hy)) yn,?_⟩
 intro z hz
 change f.a z*(f.b y*s.T 0+zc47 q z*(f.b y*s.T 1))=f.b z*(f.a y*s.tz y)
 have w:=s.uCei root large73 wp i n z y (sub hz) (sub hy) gn (tr z) (tr y) (cr z hz) (cr y hy)
 unfold tz part at w
 rw[tz,part]
 linear_combination -w
end udK
end
section
noncomputable def msg (z:K):=f.Y0+C (z^q)*f.Y1
structure Rich where
 l:K[X]
 hl:f.H*l=Ndom
 ld:l.natDegree<=112561
 P:K->K[X]
 J:K->K[X]
 pd: ∀ z∈S,(P z).natDegree<=1048575
 jd: ∀ z∈S,f.H.natDegree<=(J z).natDegree+620412
 jh: ∀ z∈S,J z∣f.H
 jy: ∀ z∈S,J z∣P z+f.msg z
 fp: ∀ z∈S,J z^3∣f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z
 fn: ∀ z∈S,f.a z*(P z)^4+f.H*f.b z*(P z)^2+f.c z≠0
 M0:K->K[X]
 M1:K->K[X]
 M2:K->K[X]
 md0: ∀ z∈S,(M0 z).natDegree<=5615882
 md1: ∀ z∈S,(M1 z).natDegree<=3518732
 md2: ∀ z∈S,(M2 z).natDegree<=1421582
 flat0: ∀ z∈S,(M0 z).derivative=0
 flat1: ∀ z∈S,(M1 z).derivative=0
 flat2: ∀ z∈S,(M2 z).derivative=0
 m1: ∀ z∈S,f.H^2∣M1 z+(f.H*f.b z*f.msg z).derivative
 m0: ∀ z∈S,f.H^4∣M0 z+M1 z*(f.msg z)^2+M2 z*(f.msg z)^4+
  ((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z).derivative
 tight54: ∀ z∈S,(M0 z).natDegree+(2097152-f.H.natDegree)<=5615882/\
  (M1 z).natDegree+(2097152-f.H.natDegree)<=3518732/\
  (M2 z).natDegree+(2097152-f.H.natDegree)<=1421582
 lowCore72: ∀ x∈S,94000+(denominator (f.a x)).natDegree <
  (f.a x).natDegree+(2097152-f.H.natDegree)->∀ z∈S,
  (M0 z).natDegree+(2097152-f.H.natDegree)<=5584945/\
  (M1 z).natDegree+(2097152-f.H.natDegree)<=3487795/\
  (M2 z).natDegree+(2097152-f.H.natDegree)<=1390645
def Rich.restrict {f:ubr S q} (r:f.Rich) {U:Finset K} (sub:U⊆S):
 (f.restrict sub).Rich:=
 ⟨r.l,r.hl,r.ld,r.P,r.J,fun z hz=> r.pd z (sub hz),fun z hz=> r.jd z (sub hz),
  fun z hz=> r.jh z (sub hz),fun z hz=> r.jy z (sub hz),fun z hz=> r.fp z (sub hz),
  fun z hz=> r.fn z (sub hz),r.M0,r.M1,r.M2,fun z hz=> r.md0 z (sub hz),
  fun z hz=> r.md1 z (sub hz),fun z hz=> r.md2 z (sub hz),
  fun z hz=> r.flat0 z (sub hz),fun z hz=> r.flat1 z (sub hz),
  fun z hz=> r.flat2 z (sub hz),fun z hz=> r.m1 z (sub hz),fun z hz=> r.m0 z (sub hz),fun z hz=>r.tight54 z (sub hz),
  fun x hx big z hz=>r.lowCore72 x (sub hx) big z (sub hz)⟩
end
section
private theorem uAtA {x p:K[X]} (f:x.derivative=0) (h:x∣p):x∣p.derivative:=by
 obtain ⟨r,e⟩:=h
 rw[e,derivative_mul,f,zero_mul,zero_add]
 exact dvd_mul_right _ _
theorem lift47 {x y Yp a b c p0 p1 p2:K[X]} (dy:x∣Yp-y)
 (base:x^3∣a*y^4+b*y^2+c) (mid:x∣b)
 (small:x^2∣p1+(b*y).derivative)
 (big:x^4∣p0+p1*y^2+p2*y^4+((a*y^4+b*y^2+c)*y).derivative):
 x^3∣c+a*Yp^4+b*Yp^2/\x^2∣p1+(b*Yp).derivative/\
 x^4∣p0+p1*Yp^2+p2*Yp^4+((a*Yp^4+b*Yp^2+c)*Yp).derivative:=by
 let w:=Yp-y
 have ep:Yp=y+w:=by unfold w;ring
 have x2:x^2∣w^2:=pow_dvd_pow_of_dvd dy _
 have x4:x^4∣w^4:=pow_dvd_pow_of_dvd dy _
 have b2:x^2∣(b*w).derivative:=
  uAtA (uc9 _) (by rw[sq];exact mul_dvd_mul mid dy)
 have ex:a*Yp^4+b*Yp^2+c=a*y^4+b*y^2+c+a*w^4+b*w^2:=by
  rw[ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 refine ⟨?_,?_,?_⟩
 ·rw[show c+a*Yp^4+b*Yp^2=a*Yp^4+b*Yp^2+c by ring,ex]
  exact dvd_add (dvd_add base (dvd_mul_of_dvd_right
   ((pow_dvd_pow x (by decide:3<=4)).trans x4) _)) (by rw[pow_succ' x 2];exact mul_dvd_mul mid x2)
 ·rw[ep,mul_add,derivative_add,<-add_assoc]
  exact dvd_add small b2
 have xw:x^4∣((a*y^4+b*y^2+c)*w).derivative:=
  uAtA (ufG _) (by rw[pow_succ x 3];exact mul_dvd_mul base dy)
 have xP:x^4∣(p2+(a*Yp).derivative)*w^4:=dvd_mul_of_dvd_right x4 _
 have xs:x^4∣(p1+(b*y).derivative+(b*w).derivative)*w^2:=by
  rw[show (4:ℕ)=2+2 from rfl,pow_add]
  exact mul_dvd_mul (dvd_add small b2) x2
 have h:=dvd_add (dvd_add (dvd_add big xw) xP) xs
 convert h using 1
 rw[ex,ep,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 rw[show (2:ℕ)^2=4 from rfl]
 simp only[derivative_add,derivative_mul,uc9,ufG,
  zero_mul,mul_zero,zero_add,add_zero]
 ring
end
section
noncomputable def Mi (D:ubN) (i:Fin 3):=(D.Pj i).comp (X^2)
theorem uAhb (D:ubN) (i:I) (hi:2<=D.k i) (Yp:K[X])
 (ey:Yp.eval (BinaryIRSProfile.domain i)=D.y i):
 (X-C (BinaryIRSProfile.domain i))^3∣D.gj 0+D.gj 2*Yp^4+D.gj 1*Yp^2/\
 (X-C (BinaryIRSProfile.domain i))^2∣Mi D 1+(D.gj 1*Yp).derivative/\
 (X-C (BinaryIRSProfile.domain i))^4∣Mi D 0+Mi D 1*Yp^2+Mi D 2*Yp^4+
  ((D.gj 2*Yp^4+D.gj 1*Yp^2+D.gj 0)*Yp).derivative:=by
 let x:=BinaryIRSProfile.domain i
 let π:=X-C x
 let y:=D.y i
 have ep:π∣Yp-C y:=dvd_iff_isRoot.mpr (by rw[IsRoot,eval_sub,eval_C,ey,sub_self])
 have b:π∣D.gj 1:=dvd_iff_isRoot.mpr (upT i hi)
 have c:π^3∣D.gj 2*C y^4+D.gj 1*C y^2+D.gj 0:=
  (pow_dvd_pow _ (by omega:3<=2*D.k i-1)).trans (recv47 D i)
 apply lift47 ep c b
 ·have u:π^2∣(D.A0sh y 1).comp (X^2):=(u03 _ x 1).mpr
   ((pow_dvd_pow _ (show 1<=D.k i-(1:Fin 3).val by norm_num;omega)).trans (D.upQ i 1).1)
  convert u using 1
  rw[derivative_mul,derivative_C,mul_zero,add_zero,ulj]
  simp[A0sh,Bsh,Mi,y]
  ring
 ·have u:π^4∣(D.A0sh y 0).comp (X^2):=(u03 _ x 2).mpr
   ((pow_dvd_pow _ (show 2<=D.k i-(0:Fin 3).val by norm_num;omega)).trans (D.upQ i 0).1)
  convert u using 1
  simp only[derivative_mul,derivative_add,ufG,uc9,
   derivative_C,mul_zero,add_zero,ulj]
  simp[A0sh,Bsh,Mi,y]
  ring
theorem uAGD (A:Finset I):Squarefree (loc A):=by
 intro x div
 obtain ⟨r,h⟩:=div
 have xh:loc A∣(x*r)^2:=⟨r,by rw[h];ring⟩
 obtain ⟨p,hp⟩:=loc_sq _ _ xh
 have n:x*r≠0:=by
  intro e
  apply udS A
  rw[h,mul_assoc,e,mul_zero]
 have e:x*p=1:=by
  apply mul_left_cancel₀ n
  rw[mul_one,show x*r*(x*p)=loc A*p by rw[h];ring]
  exact hp.symm
 exact ⟨⟨x,p,e,by rw[mul_comm,e]⟩,rfl⟩
end
section
def Wide:Prop:=∀z∈S,170954<=(denominator (f.a z)).natDegree
theorem Wide.restrict {f:ubr S q} (w:f.Wide) {U:Finset K} (sub:U⊆S):
 (f.restrict sub).Wide:=fun z hz=> w z (sub hz)
end
section
def Wider:Prop:=∀z∈S,170954<=(denominator (f.a z)).natDegree
theorem Wider.restrict {f:ubr S q} (w:f.Wider) {U:Finset K} (sub:U⊆S):
 (f.restrict sub).Wider:=fun z hz=> w z (sub hz)
def Seed47:Prop:=
 ∀ (T:Finset K),T⊆S->85<=T.card->∀ A:K[X],
  (∀z∈T,A∣f.a z)->∀z∈S,A∣f.a z
def u9c (D:ubN):Prop:=
 8*cost D+10*(D.n0+D.n1)<=2097154+2*(denominator (D.gj 2)).natDegree+5*D.n3\/
 ∃ E n:K[X],E≠0/\n≠0/\Ndom*n^2=D.gj 1*loc (low D)^2*E/\
  8*cost D+9*(D.n0+D.n1)+E.natDegree<=2097154+2*(denominator (D.gj 2)).natDegree+5*D.n3
def Hard:Prop:=f.Wide/\f.Seed47/\∃ r:f.Rich,∀z∈S,f.b z≠0/\
 ∃ D:ubN,∃ _s:ubh D,
  f.a z=D.gj 2/\f.H*f.b z=D.gj 1/\f.c z=D.gj 0/\f.H=loc (ugY D)/\
  (cost D+(D.n0+D.n1)<=373008/\(100*cost D+200*(D.n0+D.n1)<=39607602/\250*cost D+493*(D.n0+D.n1)<=98231079)/\
   (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1122037+(denominator (D.gj 2)).natDegree/\
    (4*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=1048577+(denominator (D.gj 2)).natDegree\/
     16*(cost D+(D.n0+D.n1))+(D.n0+D.n1)<=3456936+7*(denominator (D.gj 2)).natDegree))/\
   1000*cost D+1278*(2*D.n0+D.n1)<=317345000+1210*D.n3/\
   cost D+(D.n0+D.n1)<=112561+(denominator (D.gj 2)).natDegree/\
   u9c D/\f.roots52.natDegree=D.n3/\
   924707*cost D+2460846*D.n0+1230349*D.n1<=295894000000+1146553*D.n3)/\D.n0+D.n1<=112561/\
  r.M0 z=Mi D 0/\r.M1 z=Mi D 1/\r.M2 z=Mi D 2/\D.a3=D.n3/\
  ∀y∈S,(f.c y).natDegree<=cost D+4194300
theorem Hard.restrict {f:ubr S q} (h:f.Hard) {U:Finset K} (sub:U⊆S):
 (f.restrict sub).Hard:=by
 obtain ⟨wide,seed,r,hard⟩:=h
 refine ⟨wide.restrict sub,?_,r.restrict sub,?_⟩
 ·intro T t n A all z hz
  exact seed T (Finset.Subset.trans t sub) n A all z (sub hz)
 intro z hz
 obtain ⟨a,D,s,b,c,d,e,k,l,m,n,o,f3,ac⟩:=hard z (sub hz)
 exact ⟨a,D,s,b,c,d,e,k,l,m,n,o,f3,fun y hy=>ac y (sub hy)⟩
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 850000
namespace ubr
namespace V47
noncomputable abbrev Vec:=Bool->K[X]
abbrev Mat:=Bool->Bool->K[X]
def ht (p:Vec):ℕ:=max (p false).natDegree (p true).natDegree
def prim (p:Vec):Prop:=IsCoprime (p false) (p true)
noncomputable def det (p d:Vec):=p true*d false+p false*d true
noncomputable def sq (p:Vec):Vec:=fun i=> p i^2
noncomputable def col (M:Mat) (j:Bool):Vec:=fun i=> M i j
noncomputable def atx (p:Vec) (x:K[X]):K[X]:=p false+x*p true
theorem at_le (p:Vec) (i:Bool):(p i).natDegree<=ht p:=by
 cases i
 ·exact le_max_left ..
 ·exact le_max_right ..
theorem le_ht {p:Vec} {n:ℕ} (h: ∀ i,(p i).natDegree<=n):ht p<=n:=
 max_le (h false) (h true)
theorem ach (p:Vec): ∃ i,(p i).natDegree=ht p:=by
 unfold ht
 rcases le_total (p false).natDegree (p true).natDegree with h|h
 ·exact ⟨true,(max_eq_right h).symm⟩
 ·exact ⟨false,(max_eq_left h).symm⟩
theorem prim.live {p:Vec} (a:prim p): ∃ i,p i≠0/\(p i).natDegree=ht p:=by
 obtain ⟨i,h⟩:=ach p
 by_cases n:p i≠0
 ·exact ⟨i,n,h⟩
 have ez:ht p=0:=by rw[<-h,not_ne_iff.mp n,natDegree_zero]
 have yes: ∃ k,p k≠0:=by
  by_contra! no
  obtain ⟨s,t,e⟩:=a
  simp[no] at e
 obtain ⟨k,y⟩:=yes
 exact ⟨k,y,le_antisymm (at_le _ _) (by rw[ez];omega)⟩
theorem ht_sq (p:Vec):ht (sq p)=2*ht p:=by
 unfold ht sq
 simp only[natDegree_pow]
 omega
theorem prim.squared {p:Vec} (a:prim p):prim (sq p):=by
 exact IsCoprime.pow a
theorem prim.remove {p:Vec} (cp:prim p) {z u:K[X]}
 (h: ∀ i,z∣p i*u):z∣u:=by
 obtain ⟨s,t,e⟩:=cp
 have f:=dvd_add (dvd_mul_of_dvd_right (h false) s) (dvd_mul_of_dvd_right (h true) t)
 rw[<-mul_assoc,<-mul_assoc,<-add_mul,e,one_mul] at f
 exact f
theorem prim.factor {p d:Vec} (cp:prim p) (e:det p d=0):
 ∃ r:K[X],∀ i,d i=p i*r:=by
 obtain ⟨s,t,one⟩:=cp
 have cr:p true*d false=p false*d true:=by
  unfold det at e
  simpa [CharTwo.sub_eq_add] using sub_eq_zero.mp (show p true*d false-p false*d true=0 by rw[CharTwo.sub_eq_add];exact e)
 refine ⟨s*d false+t*d true,?_⟩
 rintro (_|_)
 ·linear_combination -(d false)*one+t*cr
 ·linear_combination -(d true)*one-s*cr
theorem prim.reduced (p:Vec) (nz:p false≠0\/p true≠0):
 ∃ e:K[X],∃ r:Vec,e≠0/\(∀i,p i=e*r i)/\prim r/\e.natDegree+ht r=ht p:=by
 obtain ⟨e,a,b,en,af,at',cop⟩:=uAWh _ _ nz
 let r:Vec:=fun i=> if i then b else a
 have rr (i:Bool):p i=e*r i:=by cases i;exact af;exact at'
 have cp:prim r:=cop
 obtain ⟨i,ni,hi⟩:=cp.live
 refine ⟨e,r,en,rr,cp,le_antisymm ?_ (le_ht ?_)⟩
 ·rw[<-hi,<-natDegree_mul en ni,<-rr]
  exact at_le _ _
 ·intro j
  rw[rr]
  exact natDegree_mul_le.trans (Nat.add_le_add_left (at_le _ _) _)
theorem det_deg (p d:Vec):(det p d).natDegree<=ht p+ht d:=by
 unfold det
 apply (natDegree_add_le _ _).trans
 exact max_le (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))
  (natDegree_mul_le.trans (Nat.add_le_add (at_le _ _) (at_le _ _)))
end V47
section
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
section
noncomputable def msg47 (f:ubr S q):Vec:=fun i=> if i then f.Y1 else f.Y0
noncomputable def CM47 (t:Pack47 f False):Mat:=
 fun i j=> if i then (if j then t.c₃ else t.c₂) else (if j then t.c₁ else t.c₀)
structure Duo47 (f:ubr S q) where
 t:Pack47 f False
 e:K[X]
 g:K[X]
 p:Vec
 d:Vec
 en:e≠0
 gn:g≠0
 pp:prim p
 dd:prim d
 tf:t.R=e*p false
 tt:t.T=e*p true
 gf:t.U=g*d false
 gt:t.W=g*d true
 vt:t.V=0
 pe:e.natDegree+ht p<=373008
 dg:g.natDegree+ht d<=373008
 nz:det (V47.sq p) d≠0
 jet: ∀i j,f.H^3∣CM47 t i j+e*p j*(msg47 f i)^4+f.H*(g*d i)*(msg47 f j)^2
theorem Pack47.jet47 (t:Pack47 f False) (hq:q=1\/q=2) (hs:4<=S.card):
 ∀ i j,f.H^3∣CM47 t i j+(if j then t.T else t.R)*(msg47 f i)^4+
  f.H*(if i then t.W else t.U)*(msg47 f j)^2:=by
 have v:=(t.high id).1
 have all (z:K) (_:z∈S):
  f.H^3∣ugz (zc47 q z)
   (t.c₀+t.R*f.Y0^4+f.H*t.U*f.Y0^2) (t.c₁+t.T*f.Y0^4+f.H*t.U*f.Y1^2)
   (t.c₂+t.R*f.Y1^4+f.H*t.W*f.Y0^2) (t.c₃+t.T*f.Y1^4+f.H*t.W*f.Y1^2):=by
  have e:=t.contact z
  rw[add_assoc,zc47,uAe1,v] at e
  convert e using 1
  unfold ugz zc47
  ring
 obtain ⟨a,b,c,d⟩:=u4A hq hs all
 rintro (_|_) (_|_)
 ·exact a
 ·exact b
 ·exact c
 ·exact d
theorem Pack47.duo (t:Pack47 f False) (hq:q=1\/q=2) (hs:4<=S.card):
 Nonempty (Duo47 f):=by
 let r:Vec:=fun i=> if i then t.T else t.R
 let u:Vec:=fun i=> if i then t.W else t.U
 obtain ⟨vt,live⟩:=t.high id
 unfold rs47 at live
 rw[vt,mul_zero,sub_zero] at live
 have rn:r false≠0\/r true≠0:=by
  change t.R≠0\/t.T≠0
  by_contra! h
  simp[h.1,h.2] at live
 have un:u false≠0\/u true≠0:=by
  change t.U≠0\/t.W≠0
  by_contra! h
  simp[h.1,h.2] at live
 obtain ⟨e,p,en,ep,cp,pe⟩:=prim.reduced r rn
 obtain ⟨g,d,gn,gd,cd,dg⟩:=prim.reduced u un
 have ef:t.R=e*p false:=ep false
 have et:t.T=e*p true:=ep true
 have gf:t.U=g*d false:=gd false
 have gt:t.W=g*d true:=gd true
 refine ⟨t,e,g,p,d,en,gn,cp,cd,ef,et,gf,gt,vt,?_,?_,?_,?_⟩
 ·rw[pe]
  exact max_le t.rd t.td
 ·rw[dg]
  exact max_le t.ud t.wd
 ·intro no
  apply live
  rw[ef,et,gf,gt]
  unfold det V47.sq at no
  linear_combination e^2*g*no
 ·intro i j
  rw[<-ep,<-gd]
  exact t.jet47 hq hs i j
namespace Duo47
variable (a:Duo47 f)
noncomputable def M:Mat:=CM47 a.t
theorem cd (i j:Bool):(a.M i j).natDegree<=4567308:=by
 cases i<;>cases j
 ·exact a.t.c0d
 ·exact a.t.c1d
 ·exact a.t.c2d
 ·exact a.t.c3d
theorem cf (i j:Bool):(a.M i j).natDegree<=2470156+f.H.natDegree:=by
 cases i<;>cases j
 ·exact a.t.c0f
 ·exact a.t.c1f
 ·exact a.t.c2f
 ·exact a.t.c3f
theorem root_out (hs:100000000<=S.card)
 (N:Vec) (T:K[X]) (tn:T≠0)
 (eq: ∀i j,T^4*a.M i j+a.e*a.p j*(N i)^4+f.H*(a.g*a.d i)*T^2*(N j)^2=0):
 False:=by
 have:=a.t.card
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< a.t.I₀.card)
 obtain ⟨g,ha,hb,hc⟩:=a.t.factor z hz
 have a0:=eq false false
 have b0:=eq false true
 have a1:=eq true false
 have b1:=eq true true
 change T^4*a.t.c₀+_+_=0 at a0
 change T^4*a.t.c₁+_+_=0 at b0
 change T^4*a.t.c₂+_+_=0 at a1
 change T^4*a.t.c₃+_+_=0 at b1
 let x:=C (z^q)
 apply f.noRoot z (a.t.sub hz) (N false+x*N true) T tn
 rw[ha,hb,hc,a.tf,a.tt,a.gf,a.gt,a.vt,
  show (N false+x*N true)^4=((N false+x*N true)^2)^2 by ring,
  add_pow_char _ _ 2,add_pow_char _ _ 2]
 change g*ax47 (x^2) _ _*_+f.H*(g*bx47 (x^2) _ _ _)*_*_+g*ugz (x^2) _ _ _ _*_=0
 unfold ax47 bx47 ugz
 linear_combination g*a0+g*x^2*b0+g*x^4*a1+g*x^6*b1
end Duo47
end
namespace Duo47
variable (a:Duo47 f)
section
noncomputable def O:Vec:=fun i=> det a.p (a.M i)
noncomputable def B:K[X]:=det a.p (V47.sq (msg47 f))
theorem oh (i:Bool):f.H^3∣a.O i+f.H*a.g*a.d i*a.B:=by
 obtain ⟨l,h⟩:=a.jet i false
 obtain ⟨r,k⟩:=a.jet i true
 refine ⟨a.p true*l+a.p false*r,?_⟩
 unfold O B det V47.sq M
 linear_combination a.p true*h+a.p false*k -
  a.e*a.p false*a.p true*(msg47 f i)^4*CharTwo.two_eq_zero (R:=K[X])
theorem od:ht a.O<=ht a.p+2470156+f.H.natDegree:=by
 apply le_ht
 intro i
 have h:=(det_deg a.p (a.M i)).trans (Nat.add_le_add_left (le_ht (a.cf i)) _)
 unfold O
 omega
theorem dz:det a.d a.O=0:=by
 have div:f.H^3∣det a.d a.O:=by
  obtain ⟨l,h⟩:=a.oh false
  obtain ⟨r,k⟩:=a.oh true
  refine ⟨a.d true*l+a.d false*r,?_⟩
  unfold det
  linear_combination a.d true*h+a.d false*k-
   a.d true*a.d false*f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have he:=natDegree_le_of_dvd div n
 rw[natDegree_pow] at he
 have:=det_deg a.d a.O
 have:=f.hd
 have:=a.pe
 have:=a.dg
 have:=a.od
 omega
structure Link where
 L:K[X]
 err:K[X]
 rel: ∀ i,a.O i=f.H*a.d i*L
 low:L=a.g*a.B+f.H^2*err
 ld:L.natDegree+ht a.d<=2470156+ht a.p
theorem link:Nonempty a.Link:=by
 obtain ⟨r,rr⟩:=a.dd.factor a.dz
 have d:f.H^3∣r+f.H*a.g*a.B:=by
  apply a.dd.remove
  intro i
  convert a.oh i using 1
  rw[rr];ring
 obtain ⟨s,hs⟩:=d
 let L:=a.g*a.B+f.H^2*s
 have rl:r=f.H*L:=by
  unfold L
  linear_combination hs-f.H*a.g*a.B*CharTwo.two_eq_zero (R:=K[X])
 have rel (i:Bool):a.O i=f.H*a.d i*L:=by rw[rr,rl];ring
 refine ⟨L,s,rel,rfl,?_⟩
 by_cases zero:L=0
 ·rw[zero,natDegree_zero]
  have:=a.dg
  omega
 obtain ⟨i,ni,n⟩:=a.dd.live
 have u:=(at_le a.O i).trans a.od
 rw[rel,natDegree_mul (mul_ne_zero f.hn ni) zero,natDegree_mul f.hn ni,n] at u
 omega
end
section
theorem flat_of (h:(a.p false*a.p true).derivative=0):
 ∀i,(a.p i).derivative=0:=by
 have d:det a.p (fun i=> (a.p i).derivative)=0:=by
  unfold det
  rw[derivative_mul,mul_comm (a.p false).derivative] at h
  exact h
 obtain ⟨r,rr⟩:=a.pp.factor d
 intro i
 have v:a.p i∣(a.p i).derivative:=⟨r,rr i⟩
 by_cases z:(a.p i).natDegree=0
 ·exact derivative_of_natDegree_zero z
 exact by_contra (fun ne=> (natDegree_derivative_lt z).not_ge (natDegree_le_of_dvd v ne))
theorem denom_add {F:Type*} [Field F] [CharP F 2] {h p e:F[X]} (en:e≠0) (hn:h≠0) (pn:p≠0)
 (dp:p.derivative=0):
 (denominator (h*e*p)).natDegree+p.natDegree<=(h*e*p).natDegree/\
 (denominator (h*e*p)).natDegree<=h.natDegree+(denominator e).natDegree:=by
 let G (x:F[X]):=EuclideanDomain.gcd x x.derivative
 have ng {x:F[X]} (n:x≠0):G x≠0:=by
  intro z
  have d:G x∣x:=EuclideanDomain.gcd_dvd_left ..
  exact n (by simpa [z] using d)
 have f {x:F[X]} (n:x≠0):
  (G x).natDegree+(denominator x).natDegree=x.natDegree:=by
  let g:=EuclideanDomain.gcd x x.derivative
  have ga:g∣x:=EuclideanDomain.gcd_dvd_left _ _
  have gn:g≠0:=fun z=> n (by simpa [z] using ga)
  have fact:g*denominator x=x:=EuclideanDomain.mul_div_cancel' gn ga
  change g.natDegree+_=_
  rw[<-natDegree_mul gn (uta x n).1,fact]
 have dvd:G e*p∣G (h*e*p):=by
  apply EuclideanDomain.dvd_gcd
  ·exact mul_dvd_mul (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h) (dvd_refl _)
  rw[derivative_mul,dp,mul_zero,add_zero,derivative_mul]
  exact mul_dvd_mul (dvd_add
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left e e.derivative) h.derivative)
   (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right e e.derivative) h)) (dvd_refl _)
 have ne:=mul_ne_zero (mul_ne_zero hn en) pn
 have g:=natDegree_le_of_dvd dvd (ng ne)
 rw[natDegree_mul (ng en) pn] at g
 have h1:=f ne
 have h2:=f en
 rw[natDegree_mul (mul_ne_zero hn en) pn,natDegree_mul hn en] at h1 ⊢
 omega
theorem factored (z:K) (hz:z∈a.t.I₀):
 ∃ h:K[X],f.a z=h*a.e*atx a.p (zc47 q z)/\
 f.b z=h*a.g*atx a.d ((zc47 q z)^2)/\
 f.c z=h*ugz (zc47 q z) a.t.c₀ a.t.c₁ a.t.c₂ a.t.c₃:=by
 obtain ⟨h,ha,hb,hc⟩:=a.t.factor z hz
 refine ⟨h,?_,?_,hc⟩
 ·rw[ha,a.tf,a.tt];unfold ax47 atx;ring
 ·rw[hb,a.gf,a.gt,a.vt];unfold bx47 atx;ring
theorem linearDeg (p:Vec) {n:ℕ} (hq:q=1\/q=2) {J:Finset K}
 (hs:4<=J.card) (h: ∀z∈J,(atx p (zc47 q z)).natDegree<=n):
 ht p<=n:=by
 have c (z:K) (hz:z∈J):
  (ugz (zc47 q z) (p false) (p true) 0 0).natDegree<=n:=by
  simpa [ugz,atx] using h z hz
 obtain ⟨d,e,_⟩:=uwj hq hs c
 exact max_le d e
theorem psmall (flat: ∀i,(a.p i).derivative=0) (wide:f.Wider)
 (hq:q=1\/q=2) (hs:100000000<=S.card)
 {k den ℓ:ℕ} (ad0:∀ z∈S,(f.a z).natDegree+ℓ<=k)
 (wd0:∀ z∈S,den<=(denominator (f.a z)).natDegree) (pick:4*k+ℓ<=1122037+den):
 ht a.p<=152293:=by
 have:=a.t.card
 apply linearDeg _ hq (by omega:4<=a.t.I₀.card)
 intro z hz
 obtain ⟨h,ha,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have ad:=ad0 z (a.t.sub hz)
 have wd:=wd0 z (a.t.sub hz)
 have lb:=wide z (a.t.sub hz)
 rw[ha] at an ad lb wd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),flat,flat]
  ring
 have:=(denom_add a.en (left_ne_zero_of_mul (left_ne_zero_of_mul an))
  (right_ne_zero_of_mul an) dp).1
 omega
end
end Duo47
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1950000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
namespace Twin
variable {S:ubh D} (f:Twin S)
noncomputable def core47 {F:Type*} [Field F] (a:F[X]):=EuclideanDomain.gcd a a.derivative
theorem unP {F:Type*} [Field F] [CharP F 2] (a:F[X]) (an:a≠0) :
 (denominator a).natDegree+(core47 a).natDegree=a.natDegree:=by
 have gd:core47 a∣a:=EuclideanDomain.gcd_dvd_left a a.derivative
 have g:core47 a≠0:=by intro h;rw[h] at gd;exact an (zero_dvd_iff.mp gd)
 have dn:=(uta _ an).1
 have eq:core47 a*denominator a=a:=EuclideanDomain.mul_div_cancel' g gd
 rw[<-natDegree_mul dn g,mul_comm,eq]
include f in
theorem u4d (unpaid:¬ uwT D) :
 155428<=(denominator (D.gj 2)).natDegree/\
 (core47 (D.gj 2)).natDegree<=88162/\f.E.natDegree<=141970/\
 (loc (low D)).natDegree<=126146/\D.n3<=47323/\cost D<=373960/\155428<=cost D/\
 (core47 (D.gj 2)).natDegree+2*f.E.natDegree<=292815/\
 2*(core47 (D.gj 2)).natDegree+f.E.natDegree+4*(loc (low D)).natDegree<=504582:=by
 have g:=unP _ D.ucc
 have a:=(degABC D).1
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have sl:=f.slack
 have ev67:=f.even67
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875<=D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold uwT at unpaid
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>omega
include f in
theorem uCNF (unpaid:¬ uwT D) (u:ℕ)
 (u3:3*u<=(core47 (D.gj 2)).natDegree+f.E.natDegree)
 (u4:4*u<=(core47 (D.gj 2)).natDegree+2*f.E.natDegree) :
 u<=58775/\28*u+2*f.E.natDegree<=1822008:=by
 have g:=unP _ D.ucc
 have a:=(degABC D).1
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have sl:=f.slack
 have ev67:=f.even67
 have card:(loc (low D)).natDegree=D.n0+D.n1:=by rw[loc_deg,low_card]
 have c:(cost D:ℤ)=(D.W_F:ℤ)-5242874:=by
  have low:=D.hWF_lo
  change 5242875<=D.W_F+1 at low
  change ((D.W_F+1-5242875:ℕ):ℤ)=(D.W_F:ℤ)-5242874
  omega
 unfold uwT at unpaid
 constructor<;>lia
include f in
theorem uAnS :
 cost D+2*(loc (low D)).natDegree+f.E.natDegree<=515931/\
 2*cost D+3*(loc (low D)).natDegree<=747921/\
 cost D+(loc (low D)).natDegree<=373960:=by
 have sh:=f.cap.short
 have sh63:=f.width63
 have ec:=f.cap.high
 have sx:=f.cap.syz
 have h:=f.cap.raw
 constructor
 ·omega
 constructor<;>omega
end Twin
section
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace ubr
variable {S:Finset K} {q:ℕ}
structure Bands (f:ubr S q) (cap den mid:ℕ) where
 r:f.Rich
 ad:∀z∈S,(f.a z).natDegree+r.l.natDegree<=cap
 bd:∀z∈S,(f.b z).natDegree<=cap
 cd:∀z∈S,(f.c z).natDegree+r.l.natDegree<=4194300+cap
 wd:∀z∈S,den<=(denominator (f.a z)).natDegree
 md:∀z∈S,mid<=(f.b z).natDegree
 ld:cap=373008->r.l.natDegree<=112561
end ubr
end
section
set_option maxHeartbeats 850000
namespace ubr
open V47
variable {S:Finset K} {q:ℕ} {f:ubr S q}
namespace Duo47
variable (a:Duo47 f)
section
theorem ht_point (p:Vec) {J:Finset K} (hq:q=1\/q=2) (hs:4<=J.card)
 (b:Bool):∃z∈J,ht p<=(atx p (if b then (zc47 q z)^2 else zc47 q z)).natDegree:=by
 by_contra! e
 obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega:0< J.card)
 have:=e z hz
 have maxd:ht p<=ht p-1:=by
  cases b
  ·exact linearDeg p hq hs fun z hz => by have y:=e z hz;simp at y;omega
  have d (z:K) (hz:z∈J) :
   (ugz (zc47 q z) (p false) 0 (p true) 0).natDegree<=ht p-1:=by
   have l:(atx p (zc47 q z ^ 2)).natDegree<ht p:=e z hz
   simpa [ugz,atx] using (show (atx p (zc47 q z ^ 2)).natDegree<=ht p-1 by omega)
  obtain ⟨u,_,v,_⟩:=uwj hq hs d
  exact max_le u v
 omega
variable {k den mid:ℕ} (p:f.Bands k den mid)
end
section
variable {k den mid:ℕ} (p:f.Bands k den mid)
theorem den_le:(denominator a.e).natDegree<=a.e.natDegree:=by
 simpa using (denom_add a.en (one_ne_zero:(1:K[X])≠0)
  (one_ne_zero:(1:K[X])≠0) derivative_one).1
theorem atx_deg (r:Vec) {x:K[X]} (deg:x.natDegree=0) :
 (atx r x).natDegree<=ht r:=by
 apply (natDegree_add_le _ _).trans
 apply max_le (at_le _ _)
 apply natDegree_mul_le.trans
 rw[deg,zero_add];exact at_le _ _
theorem pp_cost (flat:∀i,(a.p i).derivative=0)
 (hq:q=1\/q=2) (hs:100000000<=S.card) :
 a.e.natDegree+ht a.p+p.r.l.natDegree<=k/\den+ht a.p+p.r.l.natDegree<=k/\
 den+a.e.natDegree+ht a.p+p.r.l.natDegree<=k+(denominator a.e).natDegree/\
 mid+a.e.natDegree+ht a.p+p.r.l.natDegree<=k+a.g.natDegree+ht a.d:=by
 have:=a.t.card
 obtain ⟨z,hz,hp⟩:=ht_point a.p hq (by omega:4<=a.t.I₀.card) false
 change ht a.p<=(atx a.p (zc47 q z)).natDegree at hp
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have ad:=p.ad z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 rw[ha] at an ad wd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),flat,flat]
  ring
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have pn:=right_ne_zero_of_mul an
 obtain ⟨m,r⟩:=denom_add a.en hn pn dp
 rw[natDegree_mul (mul_ne_zero hn a.en) pn,natDegree_mul hn a.en] at ad m
 rw[hb] at md
 have dd:=atx_deg a.d (show ((zc47 q z)^2).natDegree=0 by rw[natDegree_pow,upZ])
 have ub:=md.trans natDegree_mul_le
 rw[natDegree_mul hn a.gn] at ub
 omega
include p in
theorem dd_cost (flat:∀i,(a.p i).derivative=0)
 (hq:q=1\/q=2) (hs:100000000<=S.card) (nz:∀z∈S,f.b z≠0) :
 a.g.natDegree+ht a.d<=k/\den+a.g.natDegree+ht a.d<=k+(denominator a.e).natDegree:=by
 have:=a.t.card
 obtain ⟨z,hz,hp⟩:=ht_point a.d hq (by omega:4<=a.t.I₀.card) true
 change ht a.d<=(atx a.d ((zc47 q z)^2)).natDegree at hp
 obtain ⟨h,ha,hb,_⟩:=a.factored z hz
 have an:=f.an z (a.t.sub hz)
 have bd:=p.bd z (a.t.sub hz)
 have wd:=p.wd z (a.t.sub hz)
 have md:=p.md z (a.t.sub hz)
 have bn:f.b z≠0:=nz z (a.t.sub hz)
 rw[ha] at an wd
 rw[hb] at bn bd
 have dp:(atx a.p (zc47 q z)).derivative=0:=by
  rw[atx,derivative_add,derivative_mul,derivative_of_natDegree_zero (upZ q z),flat,flat]
  ring
 have hn:=left_ne_zero_of_mul (left_ne_zero_of_mul an)
 have pn:=right_ne_zero_of_mul an
 have:=(denom_add a.en hn pn dp).2
 rw[natDegree_mul (mul_ne_zero hn a.gn) (right_ne_zero_of_mul bn),natDegree_mul hn a.gn] at bd
 omega
end
end Duo47
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitPackOfFourthVAB47
end
