import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
set_option Elab.async false
set_option linter.all false
noncomputable section
section
section UnitAbCover60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" =>AlgebraicClosure K
local notation "ι₀" =>algebraMap K L₀
namespace Twin
variable {S:ubh D} (f:Twin S)
section
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
noncomputable def ueZ (D:ubN):=Finset.univ.filter fun j=>3<=D.k j
theorem urk:(loc (ueZ D)).natDegree=D.n3:=by
 unfold ueZ ubN.n3
 exact loc_deg (Finset.univ.filter fun j:I=>3<=D.k j)
omit [CharP F 2] in
theorem ukH (h:0< v4 i x (loc (ueZ D))):
 v4 i x Ndom=1/\v4 i x (loc (ueZ D))=1:=by
 have dvd:loc (ueZ D)∣Ndom:=by
  rw[uAXz]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=vdvd i x ndomN dvd
 have:=vnode i x
 omega
theorem uCci (y:K):
 op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
  (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2))=
   loc (ueL S)^4*f.E:=by
 rw[<-f.oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
  (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)=
  Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(f.Δ*C y)^4*(D.gj 2*Ndom) by
   rw[add_pow_char _ _ 2,<-f.dd]
   linear_combination Ndom*D.gj 1*(C y)^2*f.Δ^4*CharTwo.two_eq_zero (R:=K[X]),
  op_add,ukk _ _ _ _ (ufG _) (uku _),
  op_aM _ _ _ f.mh,mul_zero,add_zero]
include f in
theorem uD0e (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3<=D.k j):
 At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (ueL S)))/\
 At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5/\
 3<=v4 i x (D.gj 1)/\1<=v4 i x (D.gj 2):=by
 let ℓ:=X-C (BinaryIRSProfile.domain j)
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have lt:0<v4 i x ℓ:=by
  apply (vroot i x ln).mpr
  rw[hj,veval];simp[ℓ]
 have div (n:ℕ) (g:K[X]) (d:ℓ^n∣g):At4 i x g (n:ℤ):=by
  intro gn
  have:=vdvd i x gn d
  rw[vpow i x ln] at this
  exact (le_mul_of_one_le_right (Int.natCast_nonneg n) lt).trans this
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 refine ⟨?_,div 5 _ ((pow_dvd_pow _ (by omega:5<=2*D.k j-1)).trans (recv47 D j)),
  div 3 _ ((pow_dvd_pow _ (by omega:3<=2*D.k j-3)).trans
   (ujA.ul2 (D:=D) j)) bn,
  div 1 _ ((pow_dvd_pow _ (by omega:1<=2*D.k j-5)).trans (D.utB j)) D.ucc⟩
 intro nz
 by_cases hg:0< v4 i x (loc (ueL S))
 case neg=>have:=vnn i x (S.R+delta S*C (D.y j));omega
 obtain ⟨k,hk,hx⟩:=vloc i x hg
 have kj:k=j:=BinaryIRSProfile.domain.injective (i.injective (hx.symm.trans hj))
 subst k
 have val:=uvu S (Finset.mem_filter.mp hk).1
 have y:0< v4 i x (S.R+delta S*C (D.y j)):=by
  apply (vroot i x nz).mpr
  rw[hj,veval,eval_add,eval_mul,eval_C,val]
  simp[delta,CharTwo.add_self_eq_zero]
 have:=vnode i x
 have:=vsplit i x S
 have:=vnn i x (loc (low D))
 have:=vnn i x (loc (off S))
 omega
theorem u9E (h:0< v4 i x (loc (ueZ D))):
 1<=v4 i x (D.gj 2)/\3<=v4 i x (D.gj 1)/\
 2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (ueL S)))
  (5+2*v4 i x (delta S))<=4*v4 i x (loc (ueL S))+v4 i x f.E:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 obtain ⟨r,c,b,a⟩:=f.uD0e i x j hx (Finset.mem_filter.mp hj).2
 refine ⟨a,b,?_⟩
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
  (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (ueL S)^4*f.E:=f.uCci (D.y j)
 have hn:op (D.gj 2) f.κ J ≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (udS _)) f.en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
 have c2:=c.mul ((a4 i x (delta S)).pow 2)
 have jv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
 have ov:=vop i x (D.gj 2) f.κ J hn
 rw[he,vmul i x (pow_ne_zero _ (udS _)) f.en,vpow i x (udS _)] at ov
 have:=ukH i x h
 unfold J at ov
 norm_num at jv ov
 omega
theorem XfF (p:Cool f) (h:0< v4 i x (loc (ueZ D))):
 3+v4 i x (loc (off S))<=v4 i x f.E/\
 (v4 i x f.E=3->v4 i x (delta S)<=4/\3<=v4 i x p.n):=by
 obtain ⟨av,bv,ov⟩:=f.u9E i x h
 have vn:=(ukH i x h).1
 have l:=vnn i x (loc (low D))
 have o:=vnn i x (loc (off S))
 have g:=vnn i x (loc (ueL S))
 have hs:=vsplit i x S
 have d:=vnn i x (delta S)
 have ta:=vtri i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en)
  (mul_ne_zero ndomN (pow_ne_zero _ p.bn)) p.a4
 rw[vpow i x p.an,vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.ucc) f.en,
  vmul i x (C_ne_zero.mpr f.mn) D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ p.bn),vpow i x p.bn] at ta
 norm_num at ta
 constructor
 ·omega
 intro eq
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 have me:=congrArg (v4 i x) p.meb
 rw[vmul i x (mul_ne_zero (mul_ne_zero ndomN f.en) bn) (pow_ne_zero _ (udS _)),
  vmul i x (mul_ne_zero ndomN f.en) bn,vmul i x ndomN f.en,vpow i x (udS _),
  vpow i x (mul_ne_zero ndomN p.nn),vmul i x ndomN p.nn] at me
 have qe:=congrArg (v4 i x) p.qh
 rw[Q,vmul i x (mul_ne_zero f.qn (udS _)) f.en,vmul i x f.qn (udS _),
  vmul i x p.nn (pow_ne_zero _ p.an),vpow i x p.an] at qe
 have dv:=vdvd i x f.qn (show f.Δ∣f.q from ⟨_,f.qd⟩)
 have de:=f.vΔ i x
 norm_num at me qe
 omega
end
section
open ubr
variable {F:Type*} [Field F] [CharP F 2] (i:K→+* F) (x:F)
omit [CharP F 2] in
theorem xvU (h:0< v4 i x (loc (ueZ D))):v4 i x (loc (low D))=0:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 have:=vnn i x (loc (low D))
 by_contra! ne
 obtain ⟨w,hw,hwx⟩:=vloc i x (show 0< v4 i x (loc (low D)) by omega)
 have eq:w=j:=BinaryIRSProfile.domain.injective (i.injective (hwx.symm.trans hx))
 subst w
 exact (not_lt.mpr (le_trans (by decide:(2:ℕ)<=3) (Finset.mem_filter.mp hj).2))
  (Finset.mem_filter.mp hw).2
include f in
theorem uAm6 (h:0< v4 i x (loc (ueZ D))):
 v4 i x f.Δ+1<=v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 have hk:3<=D.k j:=(Finset.mem_filter.mp hj).2
 obtain ⟨av,bv,_⟩:=f.u9E i x h
 let π:=X-C (BinaryIRSProfile.domain j)
 have pn:π≠0:=X_sub_C_ne_zero _
 have pv:0<v4 i x π:=by
  apply (vroot i x pn).mpr
  rw[hx,veval];simp[π]
 have dv:π^2∣Mi D 1+(D.gj 1*C (D.y j)).derivative:=
  (uAhb D j (by omega) (C (D.y j)) (by simp)).2.1
 have u:At4 i x (Mi D 1+(D.gj 1*C (D.y j)).derivative) 2:=by
  intro n
  have:=vdvd i x n dv
  rw[vpow i x pn] at this
  norm_num only [Nat.cast_ofNat] at this
  omega
 have m1:At4 i x (Mi D 1) 2:=by
  have a:=((a4 i x (D.gj 1)).mul (a40 i x (C (D.y j)))).deriv
  have p:=u.add (a.weaken (by omega))
  rw[add_assoc,CharTwo.add_self_eq_zero,add_zero] at p
  exact p
 have eq:f.q^2*S.R=delta S*(D.gj 2*Mi D 1+D.gj 1*Mi D 2):=by
  have h1:=uk2 S 1
  have h2:=uk2 S 2
  rw[derivative_mul] at h1 h2
  rw[f.q2,derivative_mul];unfold delta Mi
  linear_combination D.gj 2*h1+D.gj 1*h2-CharTwo.two_eq_zero (R:=K[X])*D.gj 2*D.gj 1*S.R.derivative
 by_cases d:0<v4 i x (delta S)
 ·obtain ⟨rn,rp⟩:=dR_mul i x S d
  have ar:=((a4 i x (D.gj 2)).mul m1).weaken (show (3:ℤ)<=_ by omega)
  have br:=((a4 i x (D.gj 1)).mul (a40 i x (Mi D 2))).weaken (show (3:ℤ)<=_ by omega)
  have v:=(a4 i x (delta S)).mul (ar.add br)
  rw[<-eq] at v
  have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn)
  rw[vmul i x (pow_ne_zero _ f.qn) rn,vpow i x f.qn] at w
  have:=f.vΔ i x
  norm_num at w
  omega
 have qq:=congrArg (v4 i x) f.q2
 rw[vpow i x f.qn] at qq
 have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[<-f.q2];exact pow_ne_zero _ f.qn
 have v:=((a4 i x (D.gj 2)).mul (a4 i x (D.gj 1))).deriv n
 have:=f.vΔ i x
 norm_num only [Nat.cast_ofNat] at qq
 omega
end
end Twin
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2
open Polynomial ucn ubl ubi ubY ubY.ubN
open ueP ucP udk uef uby
open ucF (ueT)
open ubY.ubh uee ucB uea
open ueD
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
theorem uBi8 (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4->K[X])
 (d B T:K[X])
 (d0:∀i,d∣M i 0) (d1:∀i,d∣M i 1)
 (a0:∀i,T∣M i 0) (a1:∀i,T∣M i 1)
 (b2:∀i,B∣M i 2) (b3:∀i,B∣M i 3)
 (t3:∀i,T^2∣M i 3) (j:Fin 4):
 B*T^2*(if j.val<2 then d else 1)∣M.cramer k j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 rw[Fin.prod_univ_four]
 fin_cases j<;>norm_num[Matrix.updateCol_ne,Matrix.updateCol_self]
 ·rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_right (d1 _) _) (b2 _)) (t3 _)
 ·rw[show B*T^2*d=d*B*T^2 by ring]
  exact mul_dvd_mul (mul_dvd_mul (dvd_mul_of_dvd_left (d0 _) _) (b2 _)) (t3 _)
 ·rw[mul_comm B,sq]
  exact mul_dvd_mul (dvd_mul_of_dvd_left (mul_dvd_mul (a0 _) (a1 _)) _) (b3 _)
 ·rw[mul_comm B,sq]
  exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (a0 _) (a1 _)) (b2 _)) _
theorem uBlV (s:f.udK) (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du:∀ i,d∣s.u i)
 (M:Matrix (Fin 4) (Fin 4) K[X]) (B T:K[X])
 (rows:∀i,∃z∈S,M i=f.row z/\d∣f.a z/\B∣f.b z/\T∣f.a z/\T^2∣f.b z):
 s.D*d*(B*T^2)∣M.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact (e i).2.1
 have d1 (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have a0 (i:Fin 4):T∣M i 0:=by rw[(e i).1];exact (e i).2.2.2.1
 have a1 (i:Fin 4):T∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.1 (C ((z i)^q)^4)
 have b2 (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact (e i).2.2.1
 have b3 (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 have t3 (i:Fin 4):T^2∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.2 (C ((z i)^q)^2)
 have mb:B*T^2∣M.det:=by rw[mul_comm];exact xuI M T B a0 a1 b2 b3
 obtain ⟨E,me⟩:=mb
 by_cases n:B*T^2=0
 ·simp[me,n]
 choose k sol using fun i=>show s.D∣M i ⬝ᵥ s.wzj by rw[(e i).1];exact s.qms _ (hz i)
 have div (j:Fin 4):s.D*(if j.val<2 then d else 1)∣E*s.wzj j:=by
  obtain ⟨x,xe⟩:=uBi8 M k d B T d0 d1 a0 a1 b2 b3 t3 j
  have eq:=u1r M k s.wzj s.D sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ n
  linear_combination eq
 have v:s.D*d∣E:=by
  apply s.uAal pr de du
  ·intro j;fin_cases j
   ·simpa [wzj] using div 2
   ·simpa [wzj] using div 3
  ·intro j;fin_cases j
   ·exact div 0
   ·exact div 1
 rw[me,mul_comm (s.D*d)]
 exact mul_dvd_mul_left _ v
namespace Square
open ucb
variable {r:f.Rich} {g:s.Square} {p:Parts (s:=s) r}
theorem wg0.uDyw {z:K} (y:wg0 g p z):
 loc (Twin.ueZ y.D)∣f.a z/\loc (Twin.ueZ y.D)^2∣f.b z:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have u (x:AlgebraicClosure K):
  v4 i x (loc (Twin.ueZ y.D))<=v4 i x (f.a z)/\
  v4 i x (loc (Twin.ueZ y.D)^2)<=v4 i x (f.b z):=by
  rw[vpow i x (udS _)]
  by_cases h:0<v4 i x (loc (Twin.ueZ y.D))
  ·obtain ⟨a,b,_⟩:=y.w.u9E i x h
   rw[<-y.b,vmul i x f.hn y.zpj] at b
   rw[<-y.a] at a
   have l:=congrArg (v4 i x) r.hl
   rw[vmul i x f.hn (wg0.low (r:=r))] at l
   have:=vnn i x r.l
   have:=Twin.ukH i x h
   omega
  have:=vnn i x (f.a z)
  have:=vnn i x (f.b z)
  omega
 exact ⟨utX i (udS _) (fun x _=>(u x).1),
  utX i (pow_ne_zero _ (udS _)) (fun x _=>(u x).2)⟩
end Square
end udK
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitAbCover60
end
section
section UnitGroupOfFourthAbCoeffs47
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
section
end
section
def Square.zBU {s:f.udK} (g:s.Square) (U:Finset K):Prop:=
 ∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z)->
  ∀ B P:K[X],(∀z∈U,B∣f.b z)->(∀z∈U,P∣f.a z/\P^2∣f.b z)->g.t^2*(B*P^2)∣M.det
theorem zKv (hard:f.Hard) (ab:f.utM) (hq:q=1\/q=2) (hs:10000000000<=S.card)
 (flat:∀i,s.T i=0):
 (∃U:Finset K,∃sub:U⊆S,500000000<=U.card/\(f.restrict sub).Dependent)\/
 ∃s':f.udK,∃g:s'.Square,∃U⊆S,9000000000<=U.card/\g.zBU U:=by
 obtain ⟨r,rf,rp⟩:=s.primitive flat
 obtain ⟨d,k,dn,eq,du⟩:=r.uAvE rf
 have de:d∣r.D:=⟨_,eq⟩
 obtain ⟨U,sub,large,da⟩:=r.zSY rp hq dn de du
 by_cases e:(f.restrict sub).Dependent
 ·have:=(natDegree_le_of_dvd de r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain ⟨A,an,rows⟩:=(f.restrict sub).uABw e
 have full (i:Fin 4):∃z∈S,A i=f.row z/\d∣f.a z:=by
  obtain ⟨z,hz,g⟩:=rows i
  exact ⟨z,sub hz,g,da z hz⟩
 have dv:=r.qnn rp de du A full
 have bd:=r.zVs A an (fun i =>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) dv
 let t:f.udK:=
  ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i =>d*r.U i,fun i =>d*r.V i,
   fun i =>d*r.u i,fun i =>d*r.v i,bd.2.1,bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,
   fun i =>by rw[r.ui];ring,fun i =>by rw[r.vi];ring⟩
 have td:t.D=(d*k)^2:=by change r.D*d=_;rw[eq];ring
 have tf (i:Fin 2):t.T i=0:=by
  change (r.D*d*(d*r.u i)).derivative=0
  have h:(r.D*r.u i).derivative=0:=rf i
  rw[show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
   uc9,h,zero_mul,mul_zero,zero_add]
 have full2 (i:Fin 4):∃z∈S,A i=f.row z/\d∣f.a z/\f.roots52^2∣f.b z/\(1:K[X])∣f.a z:=by
  obtain ⟨z,hz,e,u⟩:=full i
  exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
 have strong:=r.zJO rp de du A (f.roots52^2) 1 rfl full2 (isCoprime_one_right)
 rw[one_pow,mul_one] at strong
 have rn:=ne_zero_of_dvd_ne_zero an strong
 have hi:=natDegree_le_of_dvd strong an
 rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow,natDegree_pow] at hi
 rw[show 2*(2*f.roots52.natDegree)=4*f.roots52.natDegree by omega] at hi
 have mass:=t.wdp hard (.inr ab) A an (fun i=>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) hi
 obtain ⟨g⟩:=t.uux mass (d*k) td tf
 have deg:=(natDegree_le_of_dvd de r.dn).trans r.dd
 refine ⟨t,g,U,sub,by omega,?_⟩
 intro M hm B P b p
 rw[<-g.dn]
 refine r.uBlV rp de du M B P ?_
 intro i
 obtain ⟨z,hz,h⟩:=hm i
 exact ⟨z,sub hz,h,da z hz,b z hz,p z hz⟩
end
section
variable {F:Type*} [Field F] [CharP F 2]
theorem ueG.jPZ {u:K->K[X]} {i:ℕ} {T:Finset K} (ι:K→+* F) (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty)
 (n:∀z∈T,u z≠0) (p:K[X]):
 ∃ U⊆T,T.card<=U.card+p.natDegree*i/\∀z∈U,∀w∈U,∀x∈(p.map ι).roots.toFinset,
  rootMultiplicity x ((u z).map ι)=rootMultiplicity x ((u w).map ι):=by
 have uAlS (p:K[X]):(p.map ι).roots.toFinset.card<=p.natDegree:=by
  apply (Multiset.toFinset_card_le _).trans
  exact (card_roots' _).trans (natDegree_map ι).le
 let d (x:F) (z:K):=rootMultiplicity x ((u z).map ι)
 choose h hmem hmin using fun x:F =>Finset.exists_min_image T (d x) ne
 let V (x:F):=T.filter fun z =>d x (h x)<d x z
 have bd (x:F):(V x).card<=i:=by
  by_contra! m
  have vs:V x⊆S:=(Finset.filter_subset _ _).trans sub
  have k:d x (h x)+1<=d x (h x):=by
   apply (le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
   conv_rhs =>rw[hu.interpolate vs m _ (sub (hmem x)),Polynomial.map_sum]
   apply Finset.dvd_sum
   intro z hz
   rw[Polynomial.map_mul]
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
    (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
  omega
 let A:=((p.map ι).roots.toFinset).biUnion V
 have cap:A.card<=p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans
  have b:=Finset.sum_le_card_nsmul ((p.map ι).roots.toFinset) (fun x=>(V x).card) i (fun x _ =>bd x)
  exact b.trans (Nat.mul_le_mul_right _ (uAlS p))
 have eq (w:K) (hw:w∈T\A) (x:F) (hx:x∈(p.map ι).roots.toFinset):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t =>hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw x hx =>(eq z hz x hx).trans (eq w hw x hx).symm⟩
theorem ueG.uAsy {u:K->K[X]} {n:ℕ} {U:Finset K}
 (hu:ueG S n u) (sub:U⊆S) (ne:U.Nonempty) (nz:∀z∈U,u z≠0):
 ∃V⊆U,U.card<=V.card+n/\∀z∈V,∀w∈V,(u z).natDegree=(u w).natDegree:=by
 obtain ⟨a,ha,mx⟩:=Finset.exists_max_image U (fun z=>(u z).natDegree) ne
 obtain ⟨P,pd,eq⟩:=hu (u a).natDegree
 have pn:P≠0:=by
  intro h
  have he:=eq a (sub ha)
  rw[coeff_natDegree,h,eval_zero] at he
  exact leadingCoeff_ne_zero.mpr (nz a ha) he
 have cap:P.roots.toFinset.card<=n:=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans pd)
 have keep (z:K) (hz:z∈U\P.roots.toFinset):(u z).natDegree=(u a).natDegree:=by
  obtain ⟨h,r⟩:=Finset.mem_sdiff.mp hz
  refine le_antisymm (mx z h) (le_of_not_gt ?_)
  intro small
  apply r
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots pn).mpr (show P.eval z=0 from
   (eq z (sub h)).symm.trans (coeff_eq_zero_of_natDegree_lt small))
 exact ⟨U\P.roots.toFinset,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw=>(keep z hz).trans (keep w hw).symm⟩
theorem uDKp (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
 (bn:∀z∈S,f.b z≠0) (qn:∀z∈S,(f.a z*(f.H*f.b z)).derivative≠0)
 {U:Finset K} (sub:U⊆S) (hs:9000000000<=U.card)
 (i:K→+*F) (A:K[X]) (ad:A.natDegree<=5000000):
 ∃W⊆U,3000000252<=W.card/\∀z∈W,∀w∈W,∀x:F,0< v4 i x A->
  v4 i x (f.a z)=v4 i x (f.a w)/\v4 i x (f.b z)=v4 i x (f.b w)/\
  v4 i x ((f.a z*(f.H*f.b z)).derivative)=v4 i x ((f.a w*(f.H*f.b w)).derivative):=by
 obtain ⟨V,vu,vc,va⟩:=pa.jPZ i sub (Finset.card_pos.mp (by omega))
  (fun z hz =>f.an z (sub hz)) A
 have vs:=vu.trans sub
 obtain ⟨T,tv,tc,tb⟩:=pb.jPZ i vs (Finset.card_pos.mp (by omega))
  (fun z hz =>mul_ne_zero f.hn (bn z (vs hz))) A
 have ts:=tv.trans vs
 obtain ⟨W,wt,wc,wq⟩:=(pa.mul pb).deriv.jPZ i ts (Finset.card_pos.mp (by omega))
  (fun z hz =>qn z (ts hz)) A
 have wv:=wt.trans tv
 have ws:=wv.trans vs
 refine ⟨W,wv.trans vu,by omega,?_⟩
 intro z hz w hw x ax
 have xm:x∈(A.map i).roots.toFinset:=by
  apply Multiset.mem_toFinset.mpr
  by_contra n
  change 0<(rootMultiplicity x (A.map i):ℤ) at ax
  rw[<-count_roots,Multiset.count_eq_zero.mpr n] at ax
  omega
 have b:v4 i x (f.H*f.b z)=v4 i x (f.H*f.b w):=
  congrArg (fun n:ℕ =>(n:ℤ)) (tb z (wt hz) w (wt hw) x xm)
 rw[vmul i x f.hn (bn z (ws hz)),vmul i x f.hn (bn w (ws hw))] at b
 exact ⟨congrArg (fun n:ℕ =>(n:ℤ)) (va z (wv hz) w (wv hw) x xm),add_left_cancel b,
  congrArg (fun n:ℕ =>(n:ℤ)) (wq z hz w hw x xm)⟩
end
end udK
end
end ubr
end
section
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open ucb
section
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i:K→+* F)
theorem xRg (x:F) (a:K[X]) (an:a≠0):v4 i x a<=a.natDegree:=by
 have b:=natDegree_le_of_dvd (pow_rootMultiplicity_dvd (a.map i) x) (mapN i an)
 rw[natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_map] at b
 exact Int.ofNat_le.mpr b
theorem uCDS (W:Finset K) (sub:W⊆S) (hs:85<=W.card)
 (pb:ueG S 84 (fun z=>f.H*f.b z)) (bn:∀z∈S,f.b z≠0)
 (T:K[X]) (tn:T≠0)
 (same:∀z∈W,∀w∈W,∀x:F,0< v4 i x T->v4 i x (f.b z)=v4 i x (f.b w)):
 ∃ B:K[X],B≠0/\(∀z∈S,B∣f.b z)/\
  ∀z∈W,∀x:F,0< v4 i x T->v4 i x (f.b z)<=v4 i x B:=by
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0< W.card by omega)
 let B:=EuclideanDomain.gcd (f.b y) (T^373008)
 have byn:=bn y (sub hy)
 have n:B≠0:=fun h=>byn (EuclideanDomain.gcd_eq_zero_iff.mp h).1
 have dv:B∣f.b y:=EuclideanDomain.gcd_dvd_left _ _
 have dc:∀z∈W,B∣f.b z:=by
  intro z hz
  apply utX i n
  intro x _
  by_cases h:0< v4 i x T
  ·rw[same z hz y hy x h]
   exact vdvd i x byn dv
  have d:B∣T^373008:=EuclideanDomain.gcd_dvd_right _ _
  have a:=vdvd i x (pow_ne_zero _ tn) d
  rw[vpow i x tn] at a
  have:=vnn i x (f.b z)
  omega
 refine ⟨B,n,?_,?_⟩
 ·intro z hz
  apply (mul_dvd_mul_iff_left f.hn).mp
  have e:=pb.interpolate sub (by omega) z hz
  rw[e]
  exact Finset.dvd_sum fun u hu =>dvd_mul_of_dvd_right (mul_dvd_mul_left _ (dc u hu)) _
 intro z hz x h
 rw[same z hz y hy x h]
 have bd:=(xRg i x _ byn).trans (Int.ofNat_le.mpr (f.bd y (sub hy)))
 have g:At4 i x B (v4 i x (f.b y)):=by
  rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (f.b y) (T^373008)]
  exact (((a4 i x _).mul (a40 i x _)).weaken (by omega)).add
   ((((a4 i x T).pow 373008).mul (a40 i x _)).weaken (by clear * - bd h;omega))
 exact g n
end
section
theorem uBSy {T:Finset K} {d:K[X]} (A:Matrix (Fin 4) (Fin 4) K[X])
 (an:A.det≠0) (rows:∀ i,∃z∈T,A i=f.row z)
 (div:s.D*d∣A.det) (data:∀z∈T,wg0 g p z) (κ:ℕ)
 (st:∀z,∀h:z∈T,cost (data z h).D+r.l.natDegree=κ):
 (s.D*d).natDegree+2*r.l.natDegree<=4*κ/\
 (∀ i,(d*s.U i).natDegree<=(2097148+4*κ)-2*r.l.natDegree)/\
 (∀ i,(d*s.V i).natDegree+2*r.l.natDegree<=(4194300+4*κ)):=by
 choose z hz e using rows
 have kin:=st _ (hz 0)
 have kl:r.l.natDegree<=κ:=by omega
 let L:=r.l.natDegree
 have ll:L<=112561:=r.ld
 let B:Fin 4->K[X]:=fun i =>f.c (z i)
 let W:Fin 4->ℕ:=![κ-L,κ-L,κ,κ]
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn wg0.low,udu] at hn
 have n:f.H.natDegree+L=2097152:=hn
 have bands (i:Fin 4):(f.a (z i)).natDegree+L<=κ/\
  (f.b (z i)).natDegree<=κ/\(B i).natDegree+L<=(4194300+κ):=by
  let y:=data (z i) (hz i)
  have pr:cost y.D+r.l.natDegree=κ:=st _ (hz i)
  have bg:=congrArg natDegree y.b
  rw[natDegree_mul f.hn y.zpj] at bg
  obtain ⟨ta,tb,tc⟩:=degABC y.D
  norm_num[wY] at ta tb tc
  unfold B L
  rw[y.a,y.q0]
  clear * - pr bg ta tb tc hn
  omega
 have bounds (i j:Fin 4):(A i j).natDegree<=W j:=by
  rw[e]
  have aux (n:ℕ) {p:K[X]}:(C ((z i)^q)^n*p).natDegree<=p.natDegree:=by
   apply natDegree_mul_le.trans
   rw[<-map_pow,natDegree_C,zero_add]
  obtain ⟨a,b,_⟩:=bands i
  have ad:(f.a (z i)).natDegree<=κ-L:=by omega
  fin_cases j
  ·exact ad
  ·exact (aux 4).trans ad
  ·exact b
  ·exact (aux 2).trans b
 have cr (j:Fin 4):(A.cramer B j).natDegree+(if j.val<2 then 2 else 3)*L<=(4194300+4*κ):=by
  rw[Matrix.cramer_apply]
  have q0:=det_degree (A.updateCol j B) (fun u=>if u=j then (4194300+κ)-L else W u) (by
   intro i l
   by_cases h:l=j
   ·subst l
    rw[ite_eq_left rfl,Matrix.updateCol_self]
    have:=(bands i).2.2
    omega
   rw[ite_eq_right h,Matrix.updateCol_ne h]
   exact bounds i l)
  rw[Fin.sum_univ_four] at q0
  fin_cases j<;>norm_num[W] at q0 ⊢<;>omega
 have m (i:Fin 4):A i ⬝ᵥ s.wwR=s.D*B i:=by rw[e];exact s.qti _ (data _ (hz i)).hz
 have c:=det_degree A W bounds
 rw[Fin.sum_univ_four] at c
 have dv:=(natDegree_le_of_dvd div an).trans c
 have d0:(s.D*d).natDegree+2*L<=4*κ:=by norm_num[W] at dv;omega
 obtain ⟨u,ue⟩:=div
 have un:u≠0:=by intro h;rw[ue,h,mul_zero] at an;exact an rfl
 have deg (j:Fin 4):(d*s.wwR j).natDegree+(if j.val<2 then 2 else 3)*L<=(4194300+4*κ):=by
  have g:=u1r A B s.wwR s.D m j
  rw[ue,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=cr j
  rw[<-g,show d*u*s.wwR j=u*(d*s.wwR j) by ring] at dg
  by_cases h:d*s.wwR j=0
  ·rw[h,natDegree_zero];split<;>omega
  rw[natDegree_mul un h] at dg
  omega
 have low (p:K[X]) (h:(d*(f.H*p)).natDegree+3*L<=(4194300+4*κ)):
  (d*p).natDegree<=(2097148+4*κ)-2*L:=by
  by_cases nn:d*p=0
  ·simp[nn]
  rw[mul_left_comm,natDegree_mul f.hn nn] at h
  omega
 refine ⟨d0,?_,?_⟩
 ·intro i;fin_cases i
  ·exact low _ (deg 2)
  ·exact low _ (deg 3)
 ·intro i;fin_cases i
  ·exact deg 0
  ·exact deg 1
include g in
theorem uDym (data:∀z∈S,wg0 g p z) (κ:ℕ) (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ) (U:Finset K) (sub:U⊆S) (hs:9000000000<=U.card)
 (det:g.zBU U) (nf:¬(f.restrict sub).Dependent)
 (B:K[X]) (bn:B≠0) (bd:∀M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z)->g.t^2*B∣M.det):
 2*(g.t.natDegree+r.l.natDegree)+B.natDegree<=4*κ/\B.natDegree<=447262/\
 (∀ i,(B*s.V i).natDegree+2*r.l.natDegree<=(4194300+4*κ))/\
 ∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree<=(2097148+4*κ):=by
 obtain ⟨A,an,row⟩:=(f.restrict sub).uABw nf
 have full:∀i,∃z∈U,A i=f.row z:=by
  intro i;obtain ⟨z,h,e⟩:=row i;exact ⟨z,h,e⟩
 have d:=bd A full
 rw[<-g.dn] at d
 obtain ⟨dv,du,db⟩:=uBSy g p (T:=S) _ an (fun j=>by
  obtain ⟨z,h,e⟩:=full j;exact ⟨z,sub h,e⟩) d data κ st
 have t:=dv
 rw[g.dn,natDegree_mul (pow_ne_zero _ g.tn) bn,natDegree_pow] at t
 have ll:=r.ld
 obtain ⟨z0,hz0⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have kp:=st z0 (sub hz0)
 refine ⟨by omega,?_,db,?_⟩
 ·have ne:∃i,s.W i≠0:=by
   by_contra! h
   obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< U.card by omega)
   exact uBQO (g:=g) z (sub hz) (by simp[wz,part,h])
  obtain ⟨i,hi⟩:=ne
  have e:B^2*f.H^3*s.W i=(B*s.U i)^2+s.D*B*(B*s.V i):=by
   linear_combination B^2*s.W_eq i
  have ub:=du i
  have a:=natDegree_add_le ((B*s.U i)^2) (s.D*B*(B*s.V i))
  rw[<-e,natDegree_mul (mul_ne_zero (pow_ne_zero _ bn) (pow_ne_zero _ f.hn)) hi,
   natDegree_mul (pow_ne_zero _ bn) (pow_ne_zero _ f.hn),natDegree_pow,natDegree_pow,natDegree_pow] at a
  have b:=natDegree_mul_le (p:=s.D*B) (q:=B*s.V i)
  have v:=db i
  have hn:=congrArg natDegree r.hl
  rw[natDegree_mul f.hn wg0.low,udu] at hn
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  have wt:=(data z (sub hz)).w.uAnS
  have ki:=st z (sub hz)
  rw[<-(data z (sub hz)).lh] at wt
  have exact_cap:κ<=373960:=ki ▸ wt.2.2
  clear * - exact_cap t dv ub a b v hn ll
  omega
 ·intro z
  have d:B*(g.nz z)^2=part (fun i=>B*s.U i) (C (z^q)^2):=by rw[<-g.xjD,part,part];ring
  have u:=part_deg du (z^q) 2
  by_cases h:g.nz z=0
  ·rw[h,natDegree_zero];omega
  rw[<-d,natDegree_mul bn (pow_ne_zero _ h),natDegree_pow] at u;omega
namespace Parts
variable (B:K[X]) (κ:ℕ) (bn0:B≠0) (db:∀ i,(B*s.V i).natDegree+2*r.l.natDegree<=(4194300+4*κ))
include g bn0 db
theorem uBTH (i:Fin 2) (an:p.A i≠0):
 2*2097152+4*(p.A i).natDegree+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+(4194300+4*κ):=by
 have E:=g.wp r i
 rw[p.eq,show Ndom^3*(p.A i^4+Ndom*p.B i^4)=
  (Ndom^2*Ndom)*p.A i^4+(Ndom*p.B i)^4 by ring] at E
 have e:=congrArg derivative E
 rw[derivative_add,ufG,add_zero,derivative_mul,ufG,mul_zero,
  add_zero,derivative_mul,uc9,zero_mul,zero_add,derivative_add,
  ufG,zero_add,ue4.1] at e
 have n:=C_ne_zero.mpr ue4.2.1
 have d:=congrArg natDegree e
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ ndomN) n) (pow_ne_zero _ an),
  natDegree_mul (pow_ne_zero _ ndomN) n,natDegree_pow,natDegree_pow,
  natDegree_C,udu] at d
 have h:=natDegree_derivative_le (g.t^2*r.l^4*s.V i)
 have a:=natDegree_mul_le (p:=g.t^2*r.l^4) (q:=s.V i)
 have b:=natDegree_mul_le (p:=g.t^2) (q:=r.l^4)
 rw[natDegree_pow,natDegree_pow] at b
 have c:=r.ld
 have v:=db i
 have vn:s.V i≠0:=by
  intro vv
  rw[vv,mul_zero,map_zero,natDegree_zero] at d
  omega
 rw[natDegree_mul bn0 vn] at v
 omega
theorem ViC (i:Fin 2) (bn:p.B i≠0):
 4*(p.B i).natDegree+2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have wd:(r.l*s.W i).natDegree<=721516:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=zw3 _ _ _ (p.eq i) wd bn
 have e:=p.uBTH g B κ bn0 db i h.1
 omega
theorem FdE {z:K} (y:wg0 g p z):
 4*(p.BB z).natDegree+2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have emin:2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_contra! h
  have e (i:Fin 2):p.B i=0:=by
   by_contra n
   have:=p.ViC g B κ bn0 db i n
   omega
  apply y.bb
  simp[BB,part,e]
 have bd (i:Fin 2):4*(p.B i).natDegree+2097156+B.natDegree<=2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_cases v:p.B i=0
  ·rw[v,natDegree_zero];exact emin
  ·exact p.ViC g B κ bn0 db i v
 have b:=natDegree_add_le (p.B 0) (C (z^q)*p.B 1)
 have t:=natDegree_mul_le (p:=C (z^q)) (q:=p.B 1)
 rw[natDegree_C] at t
 have b0:=bd 0
 have b1:=bd 1
 unfold BB part
 omega
end Parts
end
section
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i:K→+* F)
structure Batch (g:s.Square) (p:Parts (s:=s) r) (i:K→+*F) where
 W:Finset K
 card:3000000000<=W.card
 row:∀z∈W,wg0 g p z
 k:zyK
 y:K
 hy:y∈S
 T:K[X]
 sp:T=Ndom*g.t*p.FF y
 sameA:∀z∈W,∀w∈W,∀x:F,0< v4 i x T->v4 i x (f.a z)=v4 i x (f.a w)
 same:∀z∈W,∀w∈W,∀x:F,0< v4 i x T->
  v4 i x (f.b z)=v4 i x (f.b w)/\
  v4 i x (f.a z*(f.H*f.b z)).derivative=v4 i x (f.a w*(f.H*f.b w)).derivative
 B:K[X]
 bn:B≠0
 bv:∀z∈W,∀x:F,0< v4 i x T->v4 i x (f.b z)<=v4 i x B
 κ:ℕ
 orders:∀z,∀h:z∈W,∀w,∀hw:w∈W,(row z h).D.k=(row w hw).D.k
 sameκ:∀z,∀h:z∈W,cost (row z h).D+r.l.natDegree=κ
 cap:2*(g.t.natDegree+r.l.natDegree)+B.natDegree<=4*κ
 bc:B.natDegree<=447262
 vd:∀ i,(B*s.V i).natDegree+2*r.l.natDegree<=4194300+4*κ
 ud:∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree<=2097148+4*κ
 uig:∀z,∀hz:z∈W,∀x:F,0<v4 i x T->
  v4 i x (f.b z)+2*v4 i x (loc (Twin.ueZ (row z hz).D))<=v4 i x B
 det60:∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈W,M i=f.row z)->g.t^2*B∣M.det
 stable68:∀z∈W,∀w∈W,(f.b z).natDegree=(f.b w).natDegree/\
  (f.a z*(f.H*f.b z)).derivative.natDegree=(f.a w*(f.H*f.b w)).derivative.natDegree
 pa73:ueG S 84 f.a
 pb73:ueG S 84 (fun z=>f.H*f.b z)
 commonB73:∀x:F,(∀z∈S,f.b z≠0->0<v4 i x (f.b z))->0<v4 i x B
include g p in
theorem uBU4 (U:Finset K) (sub:U⊆S) (hs:9000000000<=U.card)
 (det:g.zBU U) (nf:¬(f.restrict sub).Dependent)
 (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
 (data:∀z∈S,wg0 g p z) (κ:ℕ)
 (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ)
 (ord:∀z,∀h:z∈S,∀w,∀hw:w∈S,(data z h).D.k=(data w hw).D.k):Nonempty (Batch g p i):=by
 obtain ⟨y,sy⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have hy:=sub sy
 let T:=Ndom*g.t*p.FF y
 have tn:T≠0:=mul_ne_zero (mul_ne_zero ndomN g.tn) (p.fn g _ hy)
 have td:T.natDegree<=4000000:=by
  have d:=natDegree_mul_le (p:=Ndom) (q:=g.t)
  rw[udu] at d
  have q:=p.fdz g (data y hy)
  have t:=g.td
  exact natDegree_mul_le.trans (by omega)
 have bn (z:K) (h:z∈S):=(data z h).zpj
 have qn (z:K) (h:z∈S):(f.a z*(f.H*f.b z)).derivative≠0:=by
  rw[<-(data z h).qeq];exact pow_ne_zero _ (data z h).qn
 let T1:=T*f.b y
 have t1n:T1≠0:=mul_ne_zero tn (bn y hy)
 have t1d:T1.natDegree<=5000000:=by
  have:=f.bd y hy
  exact natDegree_mul_le.trans (by omega)
 have more (x:F) (h:0<v4 i x T):0<v4 i x T1:=by
  unfold T1
  rw[vmul i x tn (bn y hy)]
  have:=vnn i x (f.b y)
  omega
 obtain ⟨U₀,s₀,c₀,e₀⟩:=uDKp pa pb bn qn sub hs i T1 t1d
 obtain ⟨U₁,s₁,c₁,e₁⟩:=pb.uAsy (s₀.trans sub) (Finset.card_pos.mp (by omega))
  (fun z hz=>mul_ne_zero f.hn (bn z (sub (s₀ hz))))
 obtain ⟨W,s₂,c₂,e₂⟩:=(pa.mul pb).deriv.uAsy (s₁.trans (s₀.trans sub))
  (Finset.card_pos.mp (by omega)) (fun z hz=>qn z (sub (s₀ (s₁ hz))))
 have sw:=s₂.trans (s₁.trans s₀)
 have e:=fun z (hz:z∈W) w (hw:w∈W)=>e₀ z (s₁ (s₂ hz)) w (s₁ (s₂ hw))
 have ws:=sw.trans sub
 obtain ⟨B,n,d,v⟩:=uCDS i W ws (by omega) pb bn T1 t1n
  (fun z hz w hw x xx =>(e z hz w hw x xx).2.1)
 let P:=loc (Twin.ueZ (data y hy).D)
 have sameP (z:K) (hz:z∈S):loc (Twin.ueZ (data z hz).D)=P:=by
  unfold P Twin.ueZ
  rw[ord z hz y hy]
 have dd (M:Matrix (Fin 4) (Fin 4) K[X]) (h:∀i,∃z∈U,M i=f.row z):g.t^2*(B*P^2)∣M.det:=by
  refine det M h B P (fun z hz=>d z (sub hz)) ?_
  intro z hz
  rw[<-sameP z (sub hz)]
  exact (data z (sub hz)).uDyw
 have pn:P≠0:=udS _
 have bp:=mul_ne_zero n (pow_ne_zero 2 pn)
 obtain ⟨cap,bc,vd,ud⟩:=g.uDym p data κ st U sub hs det nf _ bp dd
 obtain ⟨k⟩:=root4
 refine ⟨⟨W,by omega,fun z hz=>data z (ws hz),k,y,hy,T,rfl,?_,?_,B*P^2,bp,?_,κ,fun z hz w hw=>ord z (ws hz) w (ws hw),fun z hz=>st z (ws hz),cap,bc,vd,ud,?_,?_,?_,pa,pb,?_⟩⟩
 ·exact fun z hz w hw x xx =>(e z hz w hw x (more x xx)).1
 ·exact fun z hz w hw x xx =>(e z hz w hw x (more x xx)).2
 ·intro z hz x ht
  rw[vmul i x n (pow_ne_zero _ pn)]
  exact (v z hz x (more x ht)).trans (le_add_of_nonneg_right (vnn ..))
 ·intro z hz x ht
  rw[sameP,vmul i x n (pow_ne_zero _ pn),vpow i x pn]
  have:=v z hz x (more x ht);omega
 ·intro M h
  apply dd
  intro j
  obtain ⟨z,hz,m⟩:=h j
  exact ⟨z,sw hz,m⟩
 ·intro z hz w hw
  have d:(f.H*f.b z).natDegree=(f.H*f.b w).natDegree:=e₁ z (s₂ hz) w (s₂ hw)
  rw[natDegree_mul f.hn (bn _ (ws hz)),natDegree_mul f.hn (bn _ (ws hw))] at d
  exact ⟨Nat.add_left_cancel d,e₂ z hz w hw⟩
 ·intro x h
  have ht:0<v4 i x T1:=by
   unfold T1
   rw[vmul i x tn (bn y hy)]
   have:=h y hy (bn y hy)
   have:=vnn i x T
   omega
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0<W.card by omega)
  have val:=v z hz x ht
  have:=h z (ws hz) (bn z (ws hz))
  rw[vmul i x n (pow_ne_zero _ pn)]
  have:=vnn i x (P^2)
  omega
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
def u (z:K):=if h:z∈b.W then (b.row z h).u b.k else 0
def β (z:K):=if h:z∈b.W then (b.row z h).β else 0
def m (z:K):=if h:z∈b.W then (b.row z h).m else 0
def A (z:K):=if h:z∈b.W then (b.row z h).A else 0
theorem sub:b.W⊆S:=fun _ h =>(b.row _ h).hz
theorem ue {z:K} (h:z∈b.W):b.u z=(b.row z h).u b.k:=dif_pos h
theorem βe {z:K} (h:z∈b.W):b.β z=(b.row z h).β:=dif_pos h
theorem me {z:K} (h:z∈b.W):b.m z=(b.row z h).m:=dif_pos h
theorem ae {z:K} (h:z∈b.W):b.A z=(b.row z h).A:=dif_pos h
theorem udg {z:K} (h:z∈b.W):(b.u z).natDegree<=128982:=by
 rw[b.ue h];exact ((b.row z h).bcaps b.k).1
theorem βdg {z:K} (h:z∈b.W):(b.β z).natDegree<=128982:=by
 rw[b.βe h];exact ((b.row z h).bcaps b.k).2.1
theorem βn {z:K} (h:z∈b.W):b.β z≠0:=by rw[b.βe h];exact (b.row z h).bn
theorem mn {z:K} (h:z∈b.W):b.m z≠0:=by rw[b.me h];exact (b.row z h).mn
theorem uty (z:K) (hz:z∈b.W):
 1000*(b.κ:ℤ)+275*(r.l.natDegree:ℤ)<=317547000+1200*(b.row z hz).D.n3:=by
 have h:=(b.row z hz).w.wr72
 rw[<-(b.row z hz).lh] at h
 have st:=b.sameκ z hz
 clear * - h st
 omega
theorem meas (z:K) (hz:z∈b.W):
 Measure (g.t.natDegree+r.l.natDegree) b.B.natDegree (b.row z hz).J.natDegree
  (b.row z hz).Δ.natDegree (over47 (b.row z hz).σ) (b.β z).natDegree
  (b.row z hz).E.natDegree (p.BB z).natDegree b.κ r.l.natDegree (b.row z hz).D.n3:=by
 let v:=b.row z hz
 have l:=v.big b.k (b.ud z)
 have k:=p.FdE g b.B b.κ b.bn b.vd v
 have a:=b.βdg hz
 rw[b.βe hz] at a
 rw[b.βe hz]
 have st:cost v.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have raw:=v.w.cap.raw
 have sh:=v.w.cap.short
 have s63:=v.w.width63
 rw[<-v.lh] at s63
 have sy:=v.w.cap.syz
 have high:=v.w.cap.high
 have wt:=v.w.uAnS
 have ac:=v.acaps
 change Measure _ _ v.J.natDegree v.Δ.natDegree (over47 v.σ) v.β.natDegree v.E.natDegree _ _ _ v.D.n3
 rw[<-v.lh] at sh wt sy raw
 rw[<-v.dd2,natDegree_pow] at sy raw
 change (3:ℤ)*v.D.n3<=v.E.natDegree at high
 constructor
 ·omega
 ·exact_mod_cast b.cap
 ·exact_mod_cast b.bc
 ·omega
 ·exact_mod_cast a
 ·exact_mod_cast k
 ·exact_mod_cast l
 ·clear * - wt ac high st
  omega
 ·clear * - s63 st
  omega
 ·unfold wg0.E
  clear * - raw st sy
  omega
 ·have u:=(v.u7Z b.k).2
  clear * - st u
  omega
end Batch
end
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
section
theorem FGP {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
 (ht:0< v4 i x b.T):
 2*v4 i x (b.row z hz).Δ+5*v4 i x (loc (Twin.ueZ (b.row z hz).D))<=4*v4 i x (b.A w)+v4 i x b.B:=by
 let y:=b.row z hz
 have h0:=(b.row w hw).vqa i x
 rw[<-b.ae hw] at h0
 have d:=vdvd i x y.qn y.qd
 have rr:=(b.same z hz w hw x ht).2
 rw[<-y.qeq,vpow i x y.qn] at rr
 have u:=vnn i x r.l
 have v:=vnn i x (b.row w hw).E
 have e:=b.bv w hw x ht
 change 2*v4 i x y.Δ+5*v4 i x (loc (Twin.ueZ y.D))<=_
 have q:v4 i x y.Δ+v4 i x (loc (Twin.ueZ y.D))<=v4 i x y.Q:=by
  by_cases h:0<v4 i x (loc (Twin.ueZ y.D))
  ·rw[(Twin.ukH i x h).2]
   exact y.w.uAm6 i x h
  omega
 by_cases tr:0<v4 i x (loc (Twin.ueZ y.D))
 ·have same:Twin.ueZ y.D=Twin.ueZ (b.row w hw).D:=by
   unfold Twin.ueZ
   rw[show y.D.k=(b.row w hw).D.k from b.orders z hz w hw]
  have trw:=tr
  rw[same] at trw
  have lim:=((b.row w hw).w.XfF i x (b.row w hw).c trw).1
  have o:=vnn i x (loc (off (b.row w hw).σ))
  have eq:=(Twin.ukH i x tr).2
  change _<=v4 i x (b.row w hw).E at lim
  omega
 omega
theorem inside {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
 (ht:0< v4 i x b.T):
 2*v4 i x (b.row z hz).Δ<=4*v4 i x (b.A w)+v4 i x b.B:=by
 have:=b.FGP hz hw x ht
 have:=vnn i x (loc (Twin.ueZ (b.row z hz).D))
 omega
theorem outside {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0):
 4*v4 i x (b.row z hz).Δ+2*v4 i x (b.row z hz).J<=8*v4 i x (p.BB z)+3*v4 i x (b.row z hz).E+2*v4 i x (Twin.core47 (f.a z)):=by
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 have f0:=vnn i x (p.FF b.y)
 have t:=vnn i x g.t
 have u:=vnn i x Ndom
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at ht
 have d:=(b.row z hz).moving i x (by omega) (by omega) m
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=vdvd i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[vmul i x n (b.row z hz).bb] at e
 omega
theorem uuz {z:K} (hz:z∈b.W) (x:F):
 let T:=v4 i x (loc (Twin.ueZ (b.row z hz).D))
 T<=v4 i x Ndom/\3*T<=v4 i x (b.row z hz).E:=by
 let y:=b.row z hz
 change v4 i x (loc (Twin.ueZ y.D))<=_/\3*v4 i x (loc (Twin.ueZ y.D))<=v4 i x y.w.E
 by_cases h:0< v4 i x (loc (Twin.ueZ y.D))
 ·have:=Twin.ukH i x h
  have:=y.w.XfF i x y.c h
  have:=vnn i x (loc (off y.σ))
  omega
 have:=vnn i x Ndom
 have:=vnn i x y.w.E
 omega
theorem u9A {z:K} (hz:z∈b.W) (x:F) (h:0<v4 i x b.T)
 (trp:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))):
 2<=v4 i x (f.b z)/\(v4 i x (b.row z hz).E=3->3<=v4 i x (f.b z)):=by
 let y:=b.row z hz
 have gj:=(y.w.u9E i x trp).2.1
 rw[<-y.b,vmul i x f.hn y.zpj] at gj
 have l:=Twin.xvU i x trp
 rw[<-y.lh] at l
 have hl:=congrArg (v4 i x) r.hl
 rw[vmul i x f.hn (wg0.low (r:=r))] at hl
 have:=Twin.ukH i x trp
 have:=b.bv z hz x h
 refine ⟨by omega,?_⟩
 intro em
 have m:=((y.w.XfF i x y.c trp).2 em).2
 have:=y.vmn i x
 have:=y.vmb i x
 change v4 i x y.E=3 at em
 omega
theorem xBV {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
 (ht:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))):
 3<=v4 i x (b.row w hw).E/\1<=v4 i x (b.A w)/\1<=v4 i x (b.β w):=by
 have same:Twin.ueZ (b.row z hz).D=Twin.ueZ (b.row w hw).D:=by
  unfold Twin.ueZ
  rw[b.orders z hz w hw]
 rw[same] at ht
 have pw:3<=v4 i x (b.row w hw).E:=by
  have:=b.uuz hw x
  omega
 refine ⟨pw,?_⟩
 let y:=b.row w hw
 rw[b.ae hw,b.βe hw]
 change 1<=v4 i x y.A/\1<=v4 i x y.β
 have pd:=((a40 i x (f.a w)).mul (a4 i x y.E)).deriv
 have bd:y.β^4=(f.a w*y.E).derivative:=by
  rw[y.a,wg0.E,wg0.β,<-y.w.js,y.c.jj,<-pow_mul]
 rw[<-bd] at pd
 have vb:=pd (pow_ne_zero 4 y.bn)
 rw[vpow i x y.bn] at vb
 have va:=vtri i x (pow_ne_zero 4 y.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en)
  (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) y.c.a4
 rw[vpow i x y.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en,
  vmul i x (C_ne_zero.mpr y.w.mn) y.D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at va
 have:=vnn i x (y.D.gj 2)
 have:=vnn i x Ndom
 change 3<=v4 i x y.w.E at pw
 change 0+v4 i x y.w.E-1<=_ at vb
 norm_num at va vb
 omega
end
end Batch
end Square
end udK
end
end ubr
end
section
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} (s:f.udK)
namespace Mob47
section
def point (q:ℕ) (u β:K->K[X]) (z:K):Fin 4->K[X]:=
 ![u z,C (z^q)*u z,β z,C (z^q)*β z]
theorem wom (hq:q=1\/q=2) {y z:K} (ne:y≠z):IsUnit (C (y^q)-C (z^q)):=by
 have sq:(C (y^q)-C (z^q))^2=zc47 q y-zc47 q z:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,sub_eq_add_neg,CharTwo.neg_eq]
  rfl
 have h:=uoh hq ne
 rw[<-sq,pow_two] at h
 exact isUnit_of_mul_isUnit_left h
private theorem update_eq (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4->K[X]):
 (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[<-cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem xgW (A:Matrix (Fin 4) (Fin 4) K[X]) (i j:Fin 4)
 (ad:∀ l k,(A l k).natDegree<=128982):
 (A.transpose.adjugate i j).natDegree<=467264:=by
 let row:Fin 4->K[X]:=fun k =>if j=k then 1 else 0
 have u:=update_eq A i row
 have w:A.transpose.adjugate i ⬝ᵥ row=A.transpose.adjugate i j:=by
  simp[dotProduct,row]
 rw[w] at u
 rw[<-u]
 rw[<- Matrix.det_transpose]
 apply (det_degree _ (fun h=>if h=i then 0 else 128982) ?_).trans (by
  rw[Fin.sum_univ_four]
  fin_cases i<;>decide)
 intro l k
 rw[Matrix.transpose_apply]
 by_cases e:k=i
 ·subst k
  rw[Matrix.updateRow_self]
  unfold row
  split<;>simp
 rw[Matrix.updateRow_ne e,if_neg e]
 exact ad _ _
def Kernel (q:ℕ) (S:Finset K) (u β:K->K[X]):Prop:=
 ∃a b c d:K[X],(a≠0\/b≠0\/c≠0\/d≠0)/\(a*d+b*c).natDegree<=934528/\
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
private theorem update {u β:K->K[X]} (no:¬Kernel q S u β)
 (A:Matrix (Fin 4) (Fin 4) K[X]) (an:A.det≠0) (i:Fin 4)
 (ad:∀ l k,(A l k).natDegree<=128982):
 ∃ z∈S,(A.updateRow i (point q u β z)).det≠0:=by
 let L:=A.transpose.adjugate i
 have hn:L 2≠0\/L 3≠0\/L 0≠0\/L 1≠0:=by
  by_contra! h
  apply an
  have e:=update_eq A i (A i)
  rw[Matrix.updateRow_eq_self] at e
  rw[e]
  change L ⬝ᵥ A i=0
  simp[dotProduct,Fin.sum_univ_four,h]
 by_contra! h
 apply no
 refine ⟨L 2,L 3,L 0,L 1,hn,?_,?_⟩
 ·have d (k:Fin 4):(L k).natDegree<=467264:=xgW A i k ad
  exact (natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (Nat.add_le_add (d 2) (d 1)))
   (natDegree_mul_le.trans (Nat.add_le_add (d 3) (d 0))))
 intro z hz
 have e:=h z hz
 rw[update_eq] at e
 change L ⬝ᵥ point q u β z=0 at e
 simp[dotProduct,Fin.sum_univ_four,point,-map_pow] at e
 linear_combination e-β z*(L 2+C (z^q)*L 3)*CharTwo.two_eq_zero (R:=K[X])
theorem uCRr {u β:K->K[X]} (ud:∀z∈S,(u z).natDegree<=128982)
 (bd:∀z∈S,(β z).natDegree<=128982)
 (det:∀ w:Fin 4->K,(∀i,w i∈S)->(Matrix.of fun i:Fin 4 =>point q u β (w i)).det=0):
 Kernel q S u β:=by
 by_contra no
 have get (m:ℕ) (hm:m<=4):
  ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0/\
   (∀ l k,(A l k).natDegree<=128982)/\∀ i:Fin 4,i.val< m->∃ z∈S,A i=point q u β z:=by
  induction m with
  | zero =>
   refine ⟨1,by rw[Matrix.det_one];exact one_ne_zero,?_,fun i hi =>by omega⟩
   intro i j
   rw[Matrix.one_apply];split<;>simp
  | succ m ih =>
   obtain ⟨A,an,ad,old⟩:=ih (by omega)
   let j:Fin 4:=⟨m,hm⟩
   obtain ⟨z,hz,n⟩:=update no A an j ad
   refine ⟨_,n,?_,?_⟩
   ·intro i k
    by_cases e:i=j
    ·subst i;rw[Matrix.updateRow_self]
     fin_cases k
     ·exact ud z hz
     ·exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact ud z hz)
     ·exact bd z hz
     ·exact natDegree_mul_le.trans (by rw[natDegree_C,zero_add];exact bd z hz)
    rw[Matrix.updateRow_ne e]
    exact ad _ _
   intro i hi
   by_cases h:i=j
   ·subst i
    exact ⟨z,hz,Matrix.updateRow_self⟩
   ·have lt:i.val< m:=by
     have:i.val≠m:=fun e =>h (Fin.ext e)
     omega
    obtain ⟨y,hy,e⟩:=old i lt
    exact ⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
 obtain ⟨A,n,_,e⟩:=get 4 le_rfl
 choose z hz ze using fun i:Fin 4 =>e i i.isLt
 have eq:A=Matrix.of fun i:Fin 4 =>point q u β (z i):=by
  ext i j:2
  rw[ze i];rfl
 exact n (eq.symm ▸ det z hz)
end
section
def Good (q:ℕ) (S:Finset K) (u β:K->K[X]) (k:ℕ):Prop:=
 ∃a b c d:K[X],a*d+b*c≠0/\(a*d+b*c).natDegree=k/\
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
def Primitive (a b c d:K[X]):Prop:=
 ∀r:K[X],r∣a->r∣b->r∣c->r∣d->IsUnit r
theorem primitive {u β:K->K[X]} {k:ℕ} (h:Good q S u β k):
 ∃a b c d:K[X],a*d+b*c≠0/\(a*d+b*c).natDegree<=k/\Primitive a b c d/\
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b):=by
 have someP:∃n,Good q S u β n:=⟨k,h⟩
 obtain ⟨a,b,c,d,ne,e,f⟩:=Nat.find_spec someP
 refine ⟨a,b,c,d,ne,e.le.trans (Nat.find_min' someP h),?_,f⟩
 intro r h1 h2 h3 h4
 obtain ⟨A,ha⟩:=h1
 obtain ⟨B,hb⟩:=h2
 obtain ⟨C0,hc⟩:=h3
 obtain ⟨D0,hd⟩:=h4
 have det:a*d+b*c=r^2*(A*D0+B*C0):=by rw[ha,hb,hc,hd];ring
 rw[det] at ne e
 have rn:r≠0:=by intro n;simp[n] at ne
 have good:Good q S u β (A*D0+B*C0).natDegree:=by
  refine ⟨A,B,C0,D0,right_ne_zero_of_mul ne,rfl,?_⟩
  intro z hz
  have e0:=f z hz
  rw[ha,hb,hc,hd] at e0
  apply mul_left_cancel₀ rn
  linear_combination e0
 have cap:=Nat.find_min' someP good
 rw[natDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),natDegree_pow] at e
 apply isUnit_iff_degree_eq_zero.mpr
 rw[degree_eq_natDegree rn,show r.natDegree=0 by omega]
 rfl
theorem zaX (a b g x y:K[X]) (ne:IsUnit (x-y))
 (p:g∣a+x*b) (r:g∣a+y*b):g∣a/\g∣b:=by
 have t:g∣(x-y)*b:=by rw[show (x-y)*b=(a+x*b)-(a+y*b) by ring];exact dvd_sub p r
 have gb:=ne.dvd_mul_left.mp t
 exact ⟨by simpa only [add_sub_cancel_right] using dvd_sub p (dvd_mul_of_dvd_right gb x),gb⟩
theorem generic (hq:q=1\/q=2) (S:Finset K) {a b c d:K[X]} (dn:a*d+b*c≠0)
 (pr:Primitive a b c d):
 ∃V⊆S,S.card<=V.card+(a*d+b*c).natDegree/\
  ∀z∈V,IsCoprime (a+C (z^q)*b) (c+C (z^q)*d):=by
 let A (z:K):=a+C (z^q)*b
 let D (z:K):=c+C (z^q)*d
 let G (z:K):=EuclideanDomain.gcd (A z) (D z)
 let E:=S.filter fun z => ¬IsCoprime (A z) (D z)
 have ga (z:K):G z∣A z:=EuclideanDomain.gcd_dvd_left _ _
 have gd (z:K):G z∣D z:=EuclideanDomain.gcd_dvd_right _ _
 have gdet (z:K):G z∣a*d+b*c:=by
  have f:a*d+b*c=A z*d+b*D z:=by
   unfold A D
   linear_combination -C (z^q)*b*d*CharTwo.two_eq_zero (R:=K[X])
  rw[f]
  exact dvd_add (dvd_mul_of_dvd_left (ga _) _) (dvd_mul_of_dvd_right (gd _) _)
 have nz (z:K):G z≠0:=ne_zero_of_dvd_ne_zero dn (gdet z)
 have cop (z w:K) (ne:z≠w):IsCoprime (G z) (G w):=by
  let r:=EuclideanDomain.gcd (G z) (G w)
  have rz:r∣G z:=EuclideanDomain.gcd_dvd_left _ _
  have rw0:r∣G w:=EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨ra,rb⟩:=zaX a b r _ _ (wom hq ne) (rz.trans (ga _)) (rw0.trans (ga _))
  obtain ⟨rc,rd⟩:=zaX c d r _ _ (wom hq ne) (rz.trans (gd _)) (rw0.trans (gd _))
  exact EuclideanDomain.gcd_isUnit_iff.mp (pr r ra rb rc rd)
 have pos (z:K) (hz:z∈E):1<=(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣a*d+b*c:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _ =>gdet z)
  exact fun z _ w _ h =>cop z w h
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _ =>nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨h,n⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun bad =>n (Finset.mem_filter.mpr ⟨h,bad⟩)
end
end Mob47
namespace Mob47
theorem project {u β:K->K[X]} {a b c d:K[X]}
 (hq:q=1\/q=2) (hs:2400000000<=S.card) (bn:∀z∈S,β z≠0)
 (n:a≠0\/b≠0\/c≠0\/d≠0) (zero:a*d+b*c=0)
 (eq:∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)):
 ∃V⊆S,2390000000<=V.card/\∃A D:K[X],IsCoprime A D/\
  ∀z∈V,u z*D=β z*A:=by
 let E:=S.filter fun z=>c+C (z^q)*d=0
 have small:E.card<=1:=by
  refine Finset.card_le_one.mpr fun z hz w hw => ?_
  by_contra ne
  obtain ⟨xz,cz⟩:=Finset.mem_filter.mp hz
  obtain ⟨xw,cw⟩:=Finset.mem_filter.mp hw
  have ax (x:K) (hx:x∈S) (cx:c+C (x^q)*d=0):a+C (x^q)*b=0:=by
   have ex:=eq x hx
   rw[cx,mul_zero] at ex
   exact (mul_eq_zero.mp ex.symm).resolve_left (bn x hx)
  have cd:=zaX c d 0 _ _ (wom hq ne) (zero_dvd_iff.mpr cz) (zero_dvd_iff.mpr cw)
  have ab:=zaX a b 0 _ _ (wom hq ne) (zero_dvd_iff.mpr (ax _ xz cz))
   (zero_dvd_iff.mpr (ax _ xw cw))
  simp only[zero_dvd_iff] at cd ab
  simp[ab,cd] at n
 let V:=S\E
 have cap:S.card<=V.card+E.card:=Finset.card_le_card_sdiff_add_card
 have nz (z:K) (hz:z∈V):c+C (z^q)*d≠0:=by
  obtain ⟨m,r⟩:=Finset.mem_sdiff.mp hz
  exact fun e =>r (Finset.mem_filter.mpr ⟨m,e⟩)
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< V.card by omega)
 obtain ⟨g,A,D,gn,cp,ag,dg⟩:=
  split_pair (A:=a+C (w^q)*b) (B:=c+C (w^q)*d) (Or.inr (nz w hw))
 refine ⟨V,Finset.sdiff_subset,by omega,A,D,cp,?_⟩
 intro z hz
 have ad:=(eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
 have old:=eq z (Finset.mem_sdiff.mp hz).1
 apply mul_left_cancel₀ gn
 rw[mul_left_comm g (u z),mul_left_comm g (β z),<-ag,<-dg]
 apply mul_left_cancel₀ (nz z hz)
 linear_combination (c+C (w^q)*d)*old+β z*(C (w^q)-C (z^q))*ad
theorem scalar {a b u β:K[X]} (cp:IsCoprime a b) (eq:u*b=β*a)
 (bn:β≠0) (gd:∀e:K[X],e∣u->e∣β->e.natDegree<=58775):
 ∃m:K[X],m.natDegree<=58775/\u=m*a/\β=m*b/\∀D:K[X],D∣u->D∣β->D∣m:=by
 have x:b∣β:=cp.symm.dvd_of_dvd_mul_right ⟨u,by rw[mul_comm b,eq]⟩
 obtain ⟨m,e⟩:=x
 have b0:b≠0:=by intro n;exact bn (by rw[e,n,zero_mul])
 have ua:u=m*a:=by
  apply mul_right_cancel₀ b0
  rw[eq,e];ring
 have ba:β=m*b:=e.trans (mul_comm _ _)
 refine ⟨m,gd m ⟨a,ua⟩ ⟨b,ba⟩,ua,ba,?_⟩
 intro D da db
 obtain ⟨x,y,h⟩:=cp
 have ee:m=x*u+y*β:=by rw[ua,ba];linear_combination -m*h
 rw[ee]
 exact dvd_add (dvd_mul_of_dvd_right da _) (dvd_mul_of_dvd_right db _)
end Mob47
theorem uCXj (hq:q=1\/q=2) {U:Finset K} (hs:2400000000<=U.card)
 (u β:K->K[X]) (bn:∀z∈U,β z≠0) (ud:∀z∈U,(u z).natDegree<=128982)
 (bd:∀z∈U,(β z).natDegree<=128982)
 (gd:∀z∈U,∀e:K[X],e∣u z->e∣β z->e.natDegree<=58775)
 (det:∀ w:Fin 4->K,(∀i,w i∈U)->(Matrix.of fun i:Fin 4 =>
  ![u (w i),C ((w i)^q)*u (w i),β (w i),C ((w i)^q)*β (w i)]).det=0):
 ∃ V⊆U,2390000000<=V.card/\∃ a b c d:K[X],∃m:K->K[X],
  (∀z∈V,(m z).natDegree<=58775/\u z=m z*(a+C (z^q)*b)/\β z=m z*(c+C (z^q)*d))/\
  ((b=0/\d=0)\/a*d+b*c≠0)/\(∀z∈V,∀D:K[X],D∣u z->D∣β z->D∣m z):=by
 obtain ⟨a,b,c,d,ne,cap,e⟩:=Mob47.uCRr (q:=q) ud bd det
 by_cases zero:a*d+b*c=0
 ·obtain ⟨V,vu,size,A,D,cp,eq⟩:=Mob47.project hq hs bn ne zero e
  have pt (z:K) (hz:z∈V):=Mob47.scalar cp (eq z hz) (bn z (vu hz)) (gd z (vu hz))
  choose! m md ma mb mg using pt
  refine ⟨V,vu,size,A,0,D,0,m,?_,Or.inl ⟨rfl,rfl⟩,mg⟩
  intro z hz
  simp only[mul_zero,add_zero]
  exact ⟨md z hz,ma z hz,mb z hz⟩
 have good:Mob47.Good q U u β (a*d+b*c).natDegree:=⟨a,b,c,d,zero,rfl,e⟩
 obtain ⟨a0,b0,c0,d0,n0,dd,pr,ee⟩:=Mob47.primitive good
 obtain ⟨V,vu,size,cp⟩:=Mob47.generic hq U n0 pr
 have pt (z:K) (hz:z∈V):=
  Mob47.scalar (cp z hz) (ee z (vu hz)) (bn z (vu hz)) (gd z (vu hz))
 choose! m md ma mb mg using pt
 exact ⟨V,vu,by omega,a0,b0,c0,d0,m,fun z hz =>⟨md z hz,ma z hz,mb z hz⟩,Or.inr n0,mg⟩
end udK
end
end ubr
end
section
set_option maxHeartbeats 1300000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} {f:ubr S q}
noncomputable section
namespace udK
variable {s:f.udK}
namespace Square
variable (g:s.Square) {r:f.Rich} (p:Parts (s:=s) r)
open ucb
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K→+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
section
theorem jeU {J:Type*} (x:F) (P:J->K[X]) (V:Finset J) (n:ℤ)
 (e:∀j∈V,At4 i x (P j) n):At4 i x (∑j∈V,P j) n:=by
 induction V using Finset.induction_on with
 | empty =>intro h;simp at h
 | @insert a V ha ih =>
  rw[Finset.sum_insert ha]
  exact (e a (Finset.mem_insert_self _ _)).add (ih fun j hj=>e j (Finset.mem_insert_of_mem hj))
theorem FAD (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (n t:ℤ)
 (e:∀j,At4 i x (R j 0) n) (h:∀j,At4 i x (R j 1) n)
 (u:∀j,At4 i x (R j 2) t) (v:∀j,At4 i x (R j 3) t):
 At4 i x R.det (2*n+2*t):=by
 rw[Matrix.det_apply']
 apply jeU
 intro σ _
 rw[Fin.prod_univ_four]
 apply At4.weaken ((a40 i x _).mul ((((e _).mul (h _)).mul (u _)).mul (v _)))
 omega
def mat (w:Fin 4->K) (a:K->K[X]):=
 Matrix.of fun j:Fin 4 =>
  ![a (w j),C ((w j)^q)*a (w j),b.β (w j),C ((w j)^q)*b.β (w j)]
theorem ua {z:K} (h:z∈b.W):b.u z=b.A z+b.k.m*b.β z:=by
 rw[b.ue h,b.ae h,b.βe h];rfl
theorem au {z:K} (h:z∈b.W):b.A z=b.u z+b.k.m*b.β z:=by
 rw[b.ua h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem shear (w:Fin 4->K) (hw:∀j,w j∈b.W):
 (b.mat w b.u).det=(b.mat w b.A).det:=by
 let R:=b.mat w b.A
 let L:=R.updateCol 0 fun j=>R j 0+b.k.m • R j 2
 have d0:L.det=R.det:=Matrix.det_updateCol_add_smul_self R (by decide:(0:Fin 4)≠2) _
 have d1:=Matrix.det_updateCol_add_smul_self L (by decide:(1:Fin 4)≠3) b.k.m
 refine Eq.trans ?_ (d1.trans d0)
 congr 1
 ext j k:1
 fin_cases k<;>simp[L,R,mat,Matrix.updateCol_apply,b.ua (hw j),-map_pow]<;>ring
set_option maxHeartbeats 280000 in
theorem uD2V (w:Fin 4->K) (hw:∀j,w j∈b.W)
 (m n:ℕ) (du:∀j,(b.u (w j)).natDegree<=m) (db:∀j,(b.β (w j)).natDegree<=n):
 (b.mat w b.A).det.natDegree<=2*m+2*n:=by
 rw[<-b.shear w hw]
 apply (det_degree _ ![m,m,n,n] ?_).trans
 ·simp[Fin.sum_univ_four];omega
 intro j k
 have d:=du j
 have e:=db j
 fin_cases k<;>simp[mat,-map_pow]
 ·exact d
 ·exact natDegree_mul_le.trans (by rw[natDegree_C];omega)
 ·exact e
 ·exact natDegree_mul_le.trans (by rw[natDegree_C];omega)
end
section
theorem xdZ (w:Fin 4->K) (hw:∀j,w j∈b.W) (z:K):
 g.t∣(b.mat w b.A).det*p.FF z/\g.t∣(b.mat w b.A).det*p.dd g z:=by
 let R:=b.mat w b.A
 let V:=![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
 have e (j:Fin 4):g.t∣R j ⬝ᵥ V:=by
  have d:=(b.row _ (hw j)).first.1
  rw[<-b.ae (hw j),<-b.βe (hw j)] at d
  convert d using 1
  simp[R,V,dotProduct,Fin.sum_univ_four,mat,Parts.FF,Parts.dd,Parts.BB,hz,part,-map_pow]
  ring
 choose B he using e
 have div (j:Fin 4):g.t∣R.det*V j:=⟨_,u1r R B V g.t he j⟩
 constructor
 ·convert dvd_add (div 2) (dvd_mul_of_dvd_right (div 3) (C (z^q))) using 1
  simp[V,R,Parts.FF,part,-map_pow];ring
 ·convert dvd_add (div 0) (dvd_mul_of_dvd_right (div 1) (C (z^q))) using 1
  simp[V,R,Parts.BB,Parts.dd,hz,part,-map_pow];ring
structure Pen (b:Batch g p i) where
 V:Finset K
 sub:V⊆b.W
 size:40100<=V.card
 qual:q=1\/q=2
 a0:K[X]
 a1:K[X]
 c0:K[X]
 c1:K[X]
 L:K->K[X]
 ld:∀z∈V,(L z).natDegree<=58775
 div71:∀z∈V,∀D:K[X],D∣b.u z->D∣b.β z->D∣L z
 common65:∀z∈V,∀w∈V,(L z).natDegree=(L w).natDegree
 ae:∀z∈V,b.A z=L z*(a0+C (z^q)*a1)
 ce:∀z∈V,b.β z=L z*(c0+C (z^q)*c1)
 kind:(a1=0/\c1=0)\/a0*c1+a1*c0≠0
 stable69:∀z∈V,∀w∈V,∀x:F,0<v4 i x Ndom->
  v4 i x (a0+C (z^q)*a1)=v4 i x (a0+C (w^q)*a1)
end
end Batch
namespace Parts
end Parts
end Square
end udK
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthAbCoeffs47
end
section
section UnitLinFixed60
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 850000
namespace ubr
variable {S:Finset K} {q:ℕ} (f:ubr S q)
theorem qSk (hq:q=1\/q=2) (hs:100000000<=S.card) (lin:f.Linear):
 ∃ U⊆S,S.card<=U.card+30000000/\∃ A B0 B1 C0 C1 C2 C3:K[X],
  A≠0/\A.natDegree<=373008/\B0.natDegree<=373008/\B1.natDegree<=373008/\
  C0.natDegree<=4567308/\C1.natDegree<=4567308/\C2.natDegree<=4567308/\C3.natDegree<=4567308/\
  ∀ z∈U,(∃ h:K[X],f.a z=h*A/\f.b z=h*(B0+zc47 q z*B1)/\
   f.c z=h*ugz (zc47 q z) C0 C1 C2 C3)/\
   f.H^3∣ugz (zc47 q z) C0 C1 C2 C3+A*(f.Y0+C (z^q)*f.Y1)^4+
   f.H*(B0+zc47 q z*B1)*(f.Y0+C (z^q)*f.Y1)^2:=by
 obtain ⟨u,v,r,rn,h⟩:=lin
 have pair:Pair47 f True r 0 u v 0:=by
  refine ⟨?_,?_,fun _=>⟨rfl,rfl⟩,fun n=>(n trivial).elim⟩
  ·intro z hz;simpa only [ax47,mul_zero,add_zero] using rn
  ·intro z hz;simpa only [ax47,bx47,mul_zero,add_zero,zc47] using h z hz
 obtain ⟨p⟩:=pair.pack hq hs
 obtain ⟨t,w⟩:=p.low trivial
 have sz:=p.card
 obtain ⟨i,hi⟩:=Finset.card_pos.mp (by omega:0< p.I₀.card)
 refine ⟨p.I₀,p.sub,by omega,p.R,p.U,p.V,p.c₀,p.c₁,p.c₂,p.c₃,?_,p.rd,p.ud,p.vd,
  p.c0d,p.c1d,p.c2d,p.c3d,?_⟩
 ·simpa only [ax47,t,mul_zero,add_zero] using p.active i hi
 intro z hz
 simpa only [ax47,bx47,t,w,mul_zero,add_zero] using And.intro (p.factor z hz) (p.contact z)
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
structure LinearJet where
 A:K[X]
 B₀:K[X]
 B₁:K[X]
 C₀:K[X]
 C₁:K[X]
 P:K[X]
 h:K->K[X]
 an:A≠0
 ad:A.natDegree<=373008
 b0d:B₀.natDegree<=373008
 b1d:B₁.natDegree<=373008
 c0d:C₀.natDegree<=4567308
 c1d:C₁.natDegree<=4567308
 pd:P.natDegree<=2470156
 ea: ∀z∈S,f.a z=h z*A
 eb: ∀z∈S,f.b z=h z*(B₀+zc47 q z*B₁)
 ec: ∀z∈S,f.c z=h z*(C₀+zc47 q z*f.H*P+zc47 q z^2*C₁)
 j0:f.H^3∣C₀+A*f.Y0^4+f.H*B₀*f.Y0^2
 j1:f.H^3∣C₁+A*f.Y1^4+f.H*B₁*f.Y1^2
 j2:f.H^2∣P+(B₀*f.Y1^2+B₁*f.Y0^2)
theorem xjw (hq:q=1\/q=2) (hs:100000000<=S.card) (lin:f.Linear):
 ∃ U:Finset K,∃sub:U⊆S,70000000<=U.card/\S.card<=U.card+30000000/\Nonempty (f.restrict sub).LinearJet:=by
 obtain ⟨U,sub,sz,A,B0,B1,C0,C1,C2,C3,an,ad,d0,d1,e0,e1,e2,e3,h⟩:=
  f.qSk hq hs lin
 let D0:=C0+A*f.Y0^4+f.H*B0*f.Y0^2
 let D1:=C1+f.H*(B0*f.Y1^2+B1*f.Y0^2)
 let D2:=C2+A*f.Y1^4+f.H*B1*f.Y1^2
 have div (z:K) (hz:z∈U):f.H^3∣ugz (zc47 q z) D0 D1 D2 C3:=by
  convert (h z hz).2 using 1
  unfold ugz D0 D1 D2 zc47
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 obtain ⟨j0,j2,j1,h3⟩:=u4A hq (by omega:4<=U.card) div
 have z3:C3=0:=by
  by_contra n
  have:=natDegree_le_of_dvd h3 n
  rw[natDegree_pow] at this
  have:=f.hd
  omega
 have hp:f.H∣C1:=by
  have v:=(dvd_pow_self f.H (by decide:3≠0)).trans j2
  have dv:=dvd_sub v (dvd_mul_right f.H (B0*f.Y1^2+B1*f.Y0^2))
  rw[show D1-f.H*(B0*f.Y1^2+B1*f.Y0^2)=C1 by unfold D1;ring] at dv
  exact dv
 obtain ⟨P,ep⟩:=hp
 have pd:P.natDegree<=2470156:=by
  by_cases pn:P=0
  ·simp[pn]
  have cubicCap69 (z:K) (hz:z∈U):
   (ugz (zc47 q z) C0 C1 C2 C3).natDegree<=2470156+f.H.natDegree:=by
   obtain ⟨g,ga,_,gc⟩:=(h z hz).1
   have gn:g≠0:=by
    intro hn
    exact f.an z (sub hz) (by rw[ga,hn,zero_mul])
   by_cases cz:ugz (zc47 q z) C0 C1 C2 C3=0
   ·rw[cz,natDegree_zero];omega
   have cap:=f.cf z (sub hz)
   rw[gc,natDegree_mul gn cz] at cap
   omega
  have bound:=(uwj hq (by omega:4<=U.card) cubicCap69).2.1
  rw[ep,natDegree_mul f.hn pn] at bound
  omega
 have jP:f.H^2∣P+(B0*f.Y1^2+B1*f.Y0^2):=by
  unfold D1 at j2
  rw[ep,<-mul_add,pow_succ' f.H 2,mul_dvd_mul_iff_left f.hn] at j2
  exact j2
 choose! g ga gb gc using fun z hz=>(h z hz).1
 refine ⟨U,sub,by omega,sz,A,B0,B1,C0,C2,P,g,an,ad,d0,d1,e0,e2,pd,ga,gb,?_,j0,j1,jP⟩
 intro z hz
 change f.c z=g z*(C0+zc47 q z*f.H*P+zc47 q z^2*C2)
 rw[gc z hz,ugz,z3,ep]
 ring
end ubr
namespace uhr
def peaks (D:ubN):=Finset.univ.filter fun i:I=>3<=D.k i
theorem xbG (S:ubh D):
 (loc (off S)*loc (ueL S))^4*(loc (off S))^4*loc (peaks D)^8∣S.Q2.comp (X^2):=by
 let G:=ueL S
 let O:=off S
 let w (i:I):=(if i∈O then 8 else 0)+(if i∈G then 4 else 0)+(if 3<=D.k i then 8 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i)=
  (loc O*loc G)^4*(loc O)^4*loc (peaks D)^8:=by
  have ofil:Finset.univ.filter (fun i=>i∈O)=O:=by ext;simp
  have gfil:Finset.univ.filter (fun i=>i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
   x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[<- Finset.prod_filter,<- Finset.prod_filter,<- Finset.prod_filter,ofil,gfil,Finset.prod_pow,Finset.prod_pow,Finset.prod_pow]
  unfold loc peaks;ring
 rw[<-he]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=>hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹,?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[<- map_mul,inv_mul_cancel₀ hn,map_one]
 intro i _
 by_cases out:i∈O
 ·obtain ⟨hi,hn⟩:=(Finset.mem_filter.mp out).2
  have ng:i∉G:=fun h=>hn (Finset.mem_filter.mp h).1
  have no: ¬S.isU0 i:=fun h=>hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(u03 _ _ _).mpr (S.uAWN i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 ·have hi:=(Finset.mem_filter.mp inn).2
  have d:=(u03 _ _ _).mpr (S.uAkR i)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 have low:D.k i<2:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun hi=>inn (Finset.mem_filter.mpr ⟨hi,h⟩)⟩)
 simp[w,out,inn,show ¬3<=D.k i by omega]
end uhr
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
def weR:ℕ:=2097152-f.H.natDegree
theorem uDLx (z:K) (hz:z∈S) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree<=1421582) (td:T.natDegree<=373008)
 (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[<-e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2]
  ring
 obtain ⟨m,me⟩:=f.fit z hz
 change f.c z+f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2=f.H^3*m at me
 let W:=f.a z*N^4+f.H*f.b z*T^2*N^2+f.c z*T^4
 have dvd:f.H^3∣W:=by
  refine ⟨T^4*m+f.a z*f.H*J^2+f.b z*T^2*J,?_⟩
  unfold W
  rw[F,E]
  linear_combination T^4*me
 have n:W≠0:=f.noRoot z hz N T tn
 have top:=natDegree_le_of_dvd dvd n
 rw[natDegree_pow] at top
 have hd:=f.hd
 have hu:=f.hu
 have a:(f.a z*N^4).natDegree<3*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  have:=f.support _ hz
  omega
 have b:(f.H*f.b z*T^2*N^2).natDegree<3*f.H.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*f.b z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*f.b z) (q:=T^2)
  have e:=natDegree_mul_le.trans (Nat.add_le_add (le_refl f.H.natDegree) (f.bd _ hz))
  rw[natDegree_pow] at d h
  omega
 have c:(f.c z*T^4).natDegree<3*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  have:=f.cf _ hz
  omega
 have d:W.natDegree<3*f.H.natDegree:=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
   (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt a b)) c)
 have:=f.hd
 omega
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem uCEM (hs:1<=S.card):(j.B₀*j.B₁).derivative=0:=by
 by_contra n
 obtain ⟨z,hz⟩:=Finset.card_pos.mp hs
 obtain ⟨T,te⟩:=(uiP _).mp (ukK (j.B₀*j.B₁))
 let B:=j.B₀+zc47 q z*j.B₁
 obtain ⟨N,ne⟩:=(uiP _).mp (ukK (B*j.P))
 have tn:T≠0:=by intro h;rw[h,zero_pow (by decide:2≠0)] at te;exact n te
 have td:T.natDegree<=373008:=by
  have m:=((natDegree_derivative_le (j.B₀*j.B₁)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add j.b0d j.b1d))
  rw[te,natDegree_pow] at m
  have:=f.hd
  omega
 have nd:N.natDegree<=1421582:=by
  have b:B.natDegree<=373008:=by
   exact (natDegree_add_le _ _).trans (max_le j.b0d
    (natDegree_mul_le.trans (by rw[upZ,zero_add];exact j.b1d)))
  have m:=((natDegree_derivative_le (B*j.P)).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add b j.pd))
  rw[ne,natDegree_pow] at m
  omega
 apply f.uDLx z hz N T tn nd td
 obtain ⟨v,e⟩:=j.j2
 have g:B*j.P+(j.B₀^2*f.Y1^2+zc47 q z*j.B₁^2*f.Y0^2+j.B₀*j.B₁*(f.msg z)^2)=
  f.H^2*(B*v):=by
  rw[msg,add_pow_char _ _ 2]
  unfold B zc47
  linear_combination (j.B₀+C (z^q)^2*j.B₁)*e
 have r:=congrArg derivative g
 rw[derivative_add,ne,derivative_add,derivative_add,derivative_mul,uc9,
  uc9,zero_mul,mul_zero,zero_add,derivative_mul,uc9,
  derivative_mul,zc47,uc9,uc9,zero_mul,mul_zero,zero_add,mul_zero,
  add_zero,zero_add,derivative_mul (f:=j.B₀*j.B₁),te,uc9,mul_zero,add_zero,
  zero_mul,zero_add,derivative_mul (f:=f.H^2),uc9,zero_mul,zero_add] at r
 exact ⟨_,r⟩
end LinearJet
end ubr
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
section
def x (q:ℕ) (z:K):K[X]:=C (z^q)
def B (z:K):=j.B₀+zc47 q z*j.B₁
def Pz (z:K):=j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁
theorem hn (z:K) (hz:z∈S):j.h z≠0:=by
 intro e
 apply f.an z hz
 rw[j.ea _ hz,e,zero_mul]
theorem local_eq (z:K):f.H^3∣j.A*(f.msg z)^4+f.H*j.B z*(f.msg z)^2+j.Pz z:=by
 let t:=zc47 q z
 have m:=mul_dvd_mul_left f.H j.j2
 rw[<-pow_succ' f.H 2] at m
 have h:=dvd_add (dvd_add j.j0 (dvd_mul_of_dvd_right j.j1 (t^2)))
  (dvd_mul_of_dvd_right m t)
 convert h using 1
 unfold msg Pz B t zc47
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 ring
structure Pencil where
 g:K[X]
 r₀:K[X]
 r₁:K[X]
 gn:g≠0
 cop:IsCoprime r₀ r₁
 e0:j.B₀=g*r₀^2
 e1:j.B₁=g*r₁^2
 L:K[X]
 lp:g*j.P=L^2
 hit:f.H∣g*(r₁*f.Y0+r₀*f.Y1)+L
end
section
private theorem xnc {a b:K[X]} (cop:IsCoprime a b)
 (flat:(a*b).derivative=0): ∃ v:K[X],a=v^2:=by
 apply (uiP _).mp
 rw[derivative_mul] at flat
 have d:a∣a.derivative:=
  cop.dvd_of_dvd_mul_right (show a∣a.derivative*b by
   rw[(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
   exact dvd_mul_right _ _)
 by_cases h:a.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra n
 exact (not_lt_of_ge (natDegree_le_of_dvd d n)) (natDegree_derivative_lt h)
theorem pencil (hard:f.Hard) (sz:1<=S.card):Nonempty j.Pencil:=by
 have active:j.B₀≠0\/j.B₁≠0:=by
  obtain ⟨z,hz⟩:=Finset.card_pos.mp sz
  obtain ⟨_,_,_,h⟩:=hard
  by_contra! h0
  exact (h z hz).1 (by rw[j.eb _ hz,h0.1,h0.2,mul_zero,zero_add,mul_zero])
 obtain ⟨g,u,v,gn,cop,e,e'⟩:=udK.split_pair active
 have flat:=j.uCEM sz
 rw[e,e',show g*u*(g*v)=g^2*(u*v) by ring,derivative_mul,
  uc9,zero_mul,zero_add] at flat
 have uv:=(mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ gn)
 obtain ⟨r₀,e0⟩:=xnc cop uv
 obtain ⟨r₁,e1⟩:=xnc cop.symm (by rw[mul_comm];exact uv)
 rw[e0,e1] at cop
 rw[e0] at e
 rw[e1] at e'
 have cp:IsCoprime r₀ r₁:=IsCoprime.mono
  (dvd_pow_self _ (by decide:2≠0)) (dvd_pow_self _ (by decide:2≠0)) cop
 have gd:g.natDegree<=373008:=by
  rcases active with n|n
  ·exact (natDegree_le_of_dvd ⟨_,e⟩ n).trans j.b0d
  ·exact (natDegree_le_of_dvd ⟨_,e'⟩ n).trans j.b1d
 let W:=g*(r₁*f.Y0+r₀*f.Y1)
 obtain ⟨w,ew⟩:=j.j2
 have E:g*j.P+W^2=f.H^2*(g*w):=by
  unfold W
  rw[mul_pow,add_pow_char _ _ 2]
  rw[e,e'] at ew
  linear_combination g*ew
 have dz:(g*j.P).derivative=0:=by
  have d:=congrArg derivative E
  rw[derivative_add,uc9,add_zero,derivative_mul (f:=f.H^2),
   uc9,zero_mul,zero_add] at d
  by_contra n
  have lb:=natDegree_le_of_dvd (show f.H^2∣(g*j.P).derivative from ⟨_,d⟩) n
  rw[natDegree_pow] at lb
  have:=natDegree_derivative_le (g*j.P)
  have:=natDegree_mul_le.trans (Nat.add_le_add gd j.pd)
  have:=f.hd
  omega
 obtain ⟨L,hL⟩:=(uiP _).mp dz
 refine ⟨g,r₀,r₁,gn,cp,e,e',L,hL,?_⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[add_pow_char _ _ 2,add_comm,<-hL]
 exact ⟨_,E⟩
end
section
theorem polar:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=0:=by
 obtain ⟨u0,e0⟩:=j.j0
 obtain ⟨u1,e1⟩:=j.j1
 obtain ⟨u2,e2⟩:=j.j2
 have E:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=
  f.H^3*(j.B₁^2*u0+j.B₀^2*u1+j.A*f.H*u2^2+j.B₀*j.B₁*u2):=by
  have d:=congrArg (fun x:K[X]=>x^2) e2
  change (j.P+_)^2=(f.H^2*u2)^2 at d
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2] at d
  linear_combination j.B₁^2*e0+j.B₀^2*e1+j.A*d+f.H*j.B₀*j.B₁*e2-
   (j.A*(j.B₁^2*f.Y0^4+j.B₀^2*f.Y1^4)+
    f.H*j.B₀*j.B₁*(j.B₁*f.Y0^2+j.B₀*f.Y1^2))*CharTwo.two_eq_zero (R:=K[X])
 let W:=j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P
 by_contra n
 have lb:=natDegree_le_of_dvd (show f.H^3∣W from ⟨_,E⟩) n
 rw[natDegree_pow] at lb
 have a:=(natDegree_mul_le (p:=j.B₁^2) (q:=j.C₀))
 have b:=(natDegree_mul_le (p:=j.B₀^2) (q:=j.C₁))
 have c:=(natDegree_mul_le (p:=j.A) (q:=j.P^2))
 rw[natDegree_pow] at a b c
 have h:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
  (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu j.b0d)) j.b1d)) j.pd)
 have:=j.ad
 have:=j.b0d
 have:=j.b1d
 have:=j.c0d
 have:=j.c1d
 have:=j.pd
 have:=f.hd
 have w:W.natDegree<=3*f.H.natDegree-1:=
  (natDegree_add_le _ _).trans (max_le
   ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (by omega) (by omega))) (by omega))) (by omega))
 omega
namespace Pencil
variable {j} (p:j.Pencil)
def r (z:K):=p.r₀+x q z*p.r₁
theorem r2 (z:K):j.B z=p.g*(p.r z)^2:=by
 rw[B,p.e0,p.e1,r,add_pow_char _ _ 2,zc47,x];ring
theorem br (z:K) (hz:z∈S):f.b z=j.h z*p.g*(p.r z)^2:=by
 rw[j.eb _ hz]
 change j.h z*j.B z=_
 rw[p.r2];ring
theorem cr (z:K):
 p.g^2*p.r₁^4*j.Pz z+p.g^2*(p.r z)^4*j.C₁+
  j.A*j.P^2+f.H*p.g^2*(p.r z)^2*p.r₁^2*j.P=0:=by
 have h:=j.polar
 rw[p.e0,p.e1] at h
 unfold Pz r x zc47
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 linear_combination h+(p.g^2*p.r₁^4*(C (z^q)^4*j.C₁+C (z^q)^2*f.H*j.P))*
  CharTwo.two_eq_zero (R:=K[X])
end Pencil
end
namespace Pencil
variable {j} (p:j.Pencil)
section
def discr (a b c:K[X]):=(a*c).derivative^2+(a*b).derivative*(b*c).derivative
theorem deal (A G g U V P Q C D:K[X])
 (gn:g≠0) (cp:IsCoprime U V) (gp:g*P=Q^2)
 (e:g^2*V^4*C+g^2*U^4*D+A*P^2+G*g^2*U^2*V^2*P=0):
 U^8∣discr A (G*g*U^2) C:=by
 have pm:g*(A*G*P).derivative=P*(A*G*g).derivative:=by
  have d:=congrArg derivative gp
  rw[uc9,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))=(A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[uc9,derivative_mul,uc9,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),ufG,
  zero_mul,zero_add,derivative_mul (f:=U^4),ufG,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),uc9,uc9,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
  (G*g*U*V)^2*Q^2:=by
  rw[<-gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,uc9,ufG,
  zero_mul,mul_zero,zero_add,add_zero] at dd
 have dd':g^2*(V^4*(G*g*C).derivative+U^4*(G*g*D).derivative)+
  P^2*(A*G*g).derivative=0:=by
  simpa only [derivative_mul] using dd
 have ee:V^4*(A*C).derivative=U^4*(A*D).derivative+U^2*V^2*(A*G*P).derivative:=by
  linear_combination cd-(U^4*(A*D).derivative+
   U^2*V^2*(A*G*P).derivative)*CharTwo.two_eq_zero (R:=K[X])
 apply (cp.pow_right).pow_left.dvd_of_dvd_mul_left (y:=V^8)
 refine ⟨discr A (G*g*V^2) D,?_⟩
 have norm (X₁ X₂:K[X]):
  discr A (G*g*X₁^2) X₂=(A*X₂).derivative^2+
   X₁^4*(A*G*g).derivative*(G*g*X₂).derivative:=by
  unfold discr
  rw[show A*(G*g*X₁^2)=A*G*g*X₁^2 by ring,
   show G*g*X₁^2*X₂=G*g*X₂*X₁^2 by ring,
   derivative_mul (f:=A*G*g),uc9,mul_zero,add_zero,
   derivative_mul (f:=G*g*X₂),uc9,mul_zero,add_zero]
  ring
 rw[norm,norm]
 have e2:=congrArg (fun t:K[X]=>t^2) ee
 change (_:K[X])^2=(_+_)^2 at e2
 rw[add_pow_char _ _ 2] at e2
 have p2:=congrArg (fun t:K[X]=>t^2) pm
 change (_:K[X])^2=_^2 at p2
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination g^2*e2+U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
end
section
def q0:=(j.A*f.H*p.g).derivative
theorem xWd (z:K) (hz:z∈S):
 (j.h z*(p.r z)^2)^4∣discr (f.a z) (f.H*f.b z) (f.c z):=by
 have cop:IsCoprime (p.r z) p.r₁:=p.cop.add_mul_right_left _
 have d:=deal _ _ _ _ _ _ _ _ _ p.gn cop p.lp (p.cr z)
 have e:discr (f.a z) (f.H*f.b z) (f.c z)=
  (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
  have rule (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    uc9,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
 rw[e,mul_pow,<-pow_mul]
 exact mul_dvd_mul_left _ d
theorem xXm (z:K) (hz:z∈S) {D:ubN} (s:ubh D)
 (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1):
 delta s∣j.h z*(p.r z)^2*p.q0*s.R:=by
 let m:=j.h z*s.R
 have ea:=uk2 s 2
 have eb:=uk2 s 1
 rw[<-a,j.ea z hz,show j.h z*j.A*s.R=j.A*m by unfold m;ring] at ea
 rw[<-b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*s.R=
  (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
  derivative_mul,uc9,zero_mul,zero_add] at eb
 refine ⟨f.H*p.g*(p.r z)^2*((D.Pj 2).comp (X^2))+j.A*((D.Pj 1).comp (X^2)),?_⟩
 have id:j.h z*(p.r z)^2*p.q0*s.R=
  f.H*p.g*(p.r z)^2*(j.A*m).derivative+j.A*((p.r z)^2*(f.H*p.g*m).derivative):=by
  rw[q0,mul_assoc j.A f.H p.g,derivative_mul,
   derivative_mul (f:=j.A) (g:=m),derivative_mul (f:=f.H*p.g) (g:=m)]
  change _=_+_
  linear_combination -(j.A*f.H*p.g*(p.r z)^2*m.derivative)*CharTwo.two_eq_zero (R:=K[X])
 rw[id,ea,eb]
 unfold delta
 ring
theorem jsk {K0 u Q B D R E:K[X]} (kn:K0≠0) (n:u≠0)
 (rel:(K0*u)^2∣D*B) (low:D∣K0*u*Q*R)
 (cu:IsCoprime u Q):
 u∣(D*E+R)*B:=by
 have a:u∣D*B:=(dvd_mul_left _ _).trans ((dvd_pow_self _ (by decide:2≠0)).trans rel)
 have b:u∣R*B:=by
  apply cu.dvd_of_dvd_mul_left
  have d:=rel.trans (mul_dvd_mul_right low B)
  rw[sq,mul_assoc (K0*u) Q R,mul_assoc (K0*u)] at d
  rw[mul_assoc Q] at d
  exact (dvd_mul_left _ _).trans ((mul_dvd_mul_iff_left (mul_ne_zero kn n)).mp d)
 rw[add_mul,mul_right_comm]
 exact dvd_add (dvd_mul_of_dvd_left a _) b
end
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
local notation "L" =>AlgebraicClosure K
local notation "ι" =>algebraMap K L
theorem uDKo (j:f.LinearJet) (pa:udK.ueG S 84 f.a) (T:K[X]) (tn:T≠0)
 (V:Finset K) (sub:V⊆S) (sz:84*T.natDegree<V.card):
 ∃W⊆V,V.card<=W.card+84*T.natDegree/\
  ∃B:K[X],∃m:K->K[X],B≠0/\∀z∈W,j.h z=B*m z/\IsCoprime (m z) T:=by
 obtain ⟨W,wv,n,all⟩:=pa.jPZ ι sub (Finset.card_pos.mp (by omega))
  (fun z hz=>f.an z (sub hz)) T
 rw[mul_comm _ 84] at n
 have ws:=wv.trans sub
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<W.card by omega)
 have yn:=j.hn y (ws hy)
 let B:=EuclideanDomain.gcd (j.h y) (T^373008)
 have bn:B≠0:=ne_zero_of_dvd_ne_zero yn (EuclideanDomain.gcd_dvd_left _ _)
 have same (z:K) (hz:z∈W) (x:L) (a:0<v4 ι x T):v4 ι x (j.h z)=v4 ι x (j.h y):=by
  have r:=all z hz y hy x (Multiset.mem_toFinset.mpr ((mem_roots (mapN ι tn)).mpr ((vroot ι x tn).mp a)))
  have h:v4 ι x (f.a z)=v4 ι x (f.a y):=congrArg Nat.cast r
  rw[j.ea z (ws hz),j.ea y (ws hy),vmul _ _ (j.hn z (ws hz)) j.an,vmul _ _ yn j.an] at h
  exact add_right_cancel h
 have dv (z:K) (hz:z∈W):B∣j.h z:=by
  apply utX ι bn
  intro x _
  by_cases a:0<v4 ι x T
  ·rw[same z hz x a];exact vdvd ι x yn (EuclideanDomain.gcd_dvd_left _ _)
  have h:=vdvd ι x (pow_ne_zero 373008 tn) (show B∣T^373008 from EuclideanDomain.gcd_dvd_right _ _)
  rw[vpow ι x tn] at h
  have:=vnn ι x (j.h z)
  omega
 choose! m hm using fun z hz=>show ∃a,j.h z=B*a from dv z hz
 refine ⟨W,wv,n,B,m,bn,fun z hz=>⟨hm z hz,?_⟩⟩
 rw[Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L]
 simp only[aeval_def,eval₂_eq_eval_map]
 intro x
 by_cases a:(T.map ι).eval x=0
 ·have v:=(vroot ι x tn).mpr a
  have hd:=(natDegree_le_of_dvd (show j.h y∣f.a y from ⟨_,j.ea y (ws hy)⟩) (f.an y (ws hy))).trans (f.ad y (ws hy))
  have bd:=(udK.Square.xRg ι x _ yn).trans (Int.ofNat_le.mpr hd)
  have g:At4 ι x B (v4 ι x (j.h y)):=by
   rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (j.h y) (T^373008)]
   exact (((a4 ι x _).mul (a40 ι x _)).weaken (by omega)).add
    ((((a4 ι x T).pow 373008).mul (a40 ι x _)).weaken (by clear * - bd v;omega))
  have h:=same z hz x v
  have nz:=j.hn z (ws hz)
  rw[hm z hz] at nz
  have mn:=right_ne_zero_of_mul nz
  rw[hm z hz,vmul ι x bn mn] at h
  left;intro e
  have:=g bn
  have:=(vroot ι x mn).mpr e
  omega
 exact Or.inr a
end Pencil
end LinearJet
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinFixed60
end
section
section UnitLinPiece60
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
def wmC (f:ubr S q):ℕ:=
 min (min 396076 ((98231079+7*f.weR)/250))
  (2*f.weR+(295894000000+1146553*f.roots52.natDegree-1230349*f.weR)/924707)
theorem zjA (f:ubr S q):319383<=f.wmC/\f.wmC<=396076/\250*f.wmC<=98231079+7*f.weR:=by
 unfold wmC
 omega
theorem qns (f:ubr S q):
 924707*f.wmC<=295894000000+619065*f.weR+1146553*f.roots52.natDegree:=by
 have hd:=f.hd
 have lo:f.weR<=112561:=by unfold weR;clear * - hd;omega
 unfold wmC
 clear * - lo
 omega
theorem zjs (f:ubr S q) {D:ubN}
 (low:D.n0+D.n1=f.weR) (root:f.roots52.natDegree=D.n3)
 (span:100*cost D+200*(D.n0+D.n1)<=39607602/\
  250*cost D+493*(D.n0+D.n1)<=98231079)
 (price:924707*cost D+2460846*D.n0+1230349*D.n1<=295894000000+1146553*D.n3):
 cost D+2*(D.n0+D.n1)<=f.wmC:=by
 unfold wmC
 rw[<-low,root]
 clear * - span price
 omega
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem hdeg2 (r:f.Rich) (z:K) (hz:z∈S) (D:ubN)
 (a₀:f.a z=D.gj 2) (b₀:f.H*f.b z=D.gj 1) (c₀:f.c z=D.gj 0):
 (j.h z).natDegree+3*f.H.natDegree<=cost D+6055536:=by
 let p:=r.P z
 let v:=j.A*p^4+f.H*j.B z*p^2+j.Pz z
 have fit:r.J z^3∣v:=by
  have jh:=r.jh z hz
  have jp:=r.jy z hz
  let u:=p+f.msg z
  have h:p=f.msg z+u:=by
   unfold u
   rw[add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have dsp:r.J z^3∣j.A*u^4:=dvd_mul_of_dvd_right
   ((pow_dvd_pow _ (by decide:3<=4)).trans (pow_dvd_pow_of_dvd jp _)) _
  have dp:r.J z^3∣f.H*j.B z*u^2:=by
   rw[pow_succ' _ 2]
   exact mul_dvd_mul (dvd_mul_of_dvd_left jh _) (pow_dvd_pow_of_dvd jp 2)
  have m:=dvd_add (dvd_add ((pow_dvd_pow_of_dvd jh 3).trans (j.local_eq z)) dsp) dp
  convert m using 1
  unfold v
  rw[h,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 have eq:f.a z*p^4+f.H*f.b z*p^2+f.c z=j.h z*v:=by
  rw[j.ea z hz,j.eb z hz,j.ec z hz]
  unfold v B Pz
  ring
 have n:j.h z*v≠0:=by rw[<-eq];exact r.fn z hz
 have d:=natDegree_le_of_dvd fit (right_ne_zero_of_mul n)
 rw[natDegree_pow] at d
 obtain ⟨ax,bx,cx⟩:=degABC D
 rw[<-a₀] at ax
 rw[<-b₀] at bx
 rw[<-c₀] at cx
 have b1:=natDegree_mul_le (p:=f.a z) (q:=p^4)
 have b2:=natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
 rw[natDegree_pow] at b1 b2
 have c:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max b1 b2)) cx)
 rw[eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
 have:p.natDegree<=1048575:=r.pd z hz
 have:=r.jd z hz
 norm_num[wY] at c ax bx
 omega
namespace Pencil
variable {j} (p:j.Pencil)
theorem xkX (A:Finset I):loc A∣Ndom:=by
 rw[show Ndom=loc Finset.univ by unfold Ndom;rfl,<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (Finset.mem_univ _)
open uhr
theorem uCCh (s:ubh D) (C₀:K[X])
 (qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*
  (loc (peaks D)^4*C₀)^2):
 ∃A:Finset I,1476740<=A.card+D.n0+(loc (off s)).natDegree/\loc A∣s.UP*C₀:=by
 let A:=D.Az.filter fun i=>D.k i≠0/\i∉off s
 refine ⟨A,?_,?_⟩
 ·let zeroSet:=Finset.univ.filter fun i=>D.k i=0
  have sub:D.Az⊆A ∪ zeroSet ∪ off s:=by
   intro i hi
   by_cases mem:i∈off s
   ·exact Finset.mem_union_right _ mem
   apply Finset.mem_union_left
   by_cases z:D.k i=0
   ·exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩)
   exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,z,mem⟩)
  have size:1476740<=D.Az.card:=D.hAz_card
  have h1:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2:=Finset.card_union_le A zeroSet
  have zd:zeroSet.card=D.n0:=by unfold zeroSet n0;congr 1
  rw[loc_deg,<-zd]
  omega
 rw[<-pow_one (loc A)]
 apply umV
 intro i hi
 rw[pow_one]
 obtain ⟨ia,kn,out⟩:=Finset.mem_filter.mp hi
 by_cases e:s.isU0 i
 ·exact dvd_mul_of_dvd_left (s.uAt9 i ia e) _
 have k:D.k i=1:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,
   fun w=>e (Finset.mem_filter.mp w).2⟩)
 have miss (B:Finset I) (n:i∉B):(loc B).eval (BinaryIRSProfile.domain i)≠0:=by
  rw[loc,eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro l hl
  rw[eval_sub,eval_X,eval_C]
  exact sub_ne_zero.mpr fun h=>n ((BinaryIRSProfile.domain.injective h).symm ▸ hl)
 have d:=s.uAWN i e
 simp only[k,one_ne_zero,ite_false,ite_true,pow_one] at d
 have z:(s.Q2.comp (X^2)).eval (BinaryIRSProfile.domain i)=0:=by
  rw[eval_comp,eval_pow,eval_X]
  exact dvd_iff_isRoot.mp d
 have mg:=miss (ueL s) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 have mp:=miss (peaks D) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 apply dvd_mul_of_dvd_right
 rw[dvd_iff_isRoot,IsRoot]
 rw[qe] at z
 simpa [eval_mul,eval_pow,miss _ out,mg,mp] using z
private theorem xYeCost (z:K) (hz:z∈S) (gr:IsCoprime (p.r z) (Ndom*p.q0))
 {D:ubN} (s:ubh D) (bn:f.b z≠0)
 (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1) (c:f.c z=D.gj 0)
 (u0 a0:K[X]) (e0:j.h z=a0*u0) (cop0:IsCoprime u0 (Ndom*p.q0)):
 u0.natDegree+2*(p.r z).natDegree+4*D.n3+428170<=2*cost D+2*(D.n0+D.n1)+D.n0:=by
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z hz,n,zero_pow (by decide:2≠0),mul_zero]
 have cn:=(cop0.of_mul_right_right.mul_left (gr.of_mul_right_right.pow_left (m:=2)))
 have cp:=(cop0.of_mul_right_left.mul_left (gr.of_mul_right_left.pow_left (m:=2)))
 have nn:a0*u0≠0:=e0 ▸ j.hn z hz
 have un:=right_ne_zero_of_mul nn
 have sr:=pow_ne_zero 2 rn
 obtain ⟨u,eu⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 0))
 obtain ⟨v,ev⟩:=(uiP _).mp (ukK (D.gj 2*D.gj 1))
 obtain ⟨w,ew⟩:=(uiP _).mp (ukK (D.gj 1*D.gj 0))
 obtain ⟨C0,nc,ic,deg⟩:=uBOI s u v w eu.symm ev.symm ew.symm
 obtain ⟨t⟩:=umv s
 have eq:discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2:=by
  rw[discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
 let m:=loc (ueL s)^2*loc (off s)^4*C0
 have dm:(j.h z*p.r z^2)^2∣delta s*m:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,show delta s*m=u^2+v*w by unfold m;rw[ic];ring,<-eq]
  exact p.xWd z hz
 have pl:=p.xXm z hz s a b
 rw[e0,mul_assoc a0] at dm pl
 have uprod:u0*p.r z^2∣s.UP*m:=jsk (left_ne_zero_of_mul nn) (mul_ne_zero un sr) dm pl cn
 have cg:=cp.of_isCoprime_of_dvd_right (xkX (ueL s))
 have co:=cp.of_isCoprime_of_dvd_right (xkX (off s))
 have hit:u0*p.r z^2∣s.UP*C0:=by
  apply (cg.pow_right.mul_right co.pow_right).dvd_of_dvd_mul_left
   (y:=loc (ueL s)^2*loc (off s)^4)
  convert uprod using 1
  unfold m
  ring
 have qe:s.Q2.comp (X^2)=(loc (off s)*loc (ueL s))^4*(loc (off s))^4*C0^2:=by
  obtain ⟨ab,ac,bc⟩:=uuj s
  have hh:(u^2+v*w)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,<-eu,<-ev,<-ew,ab,ac,bc]
   unfold delta ubh.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (uiH s))
  rw[<-hh,ic]
  ring
 have pk:loc (peaks D)^8∣C0^2:=by
  have e:=xbG s
  rw[qe] at e
  exact (mul_dvd_mul_iff_left (mul_ne_zero
   (pow_ne_zero _ (mul_ne_zero (udS _) (udS _)))
   (pow_ne_zero _ (udS _)))).mp e
 have pk4:loc (peaks D)^4∣C0:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul]
  exact pk
 obtain ⟨C',e⟩:=pk4
 have cn':C'≠0:=right_ne_zero_of_mul (show loc (peaks D)^4*C'≠0 by rw[<-e];exact nc)
 rw[e] at qe deg hit
 obtain ⟨A,load,fa⟩:=uCCh s C' qe
 have ca:=cp.of_isCoprime_of_dvd_right (xkX A)
 have cp3:=cp.of_isCoprime_of_dvd_right (xkX (peaks D))
 have kept:u0*p.r z^2∣s.UP*C':=by
  rw[mul_left_comm] at hit
  exact cp3.pow_right.dvd_of_dvd_mul_left hit
 have d:=natDegree_le_of_dvd (ca.mul_dvd kept fa) (mul_ne_zero s.UP_ne_zero cn')
 rw[natDegree_mul (mul_ne_zero un sr) (udS _),natDegree_mul un sr,natDegree_pow,
  loc_deg,natDegree_mul s.UP_ne_zero cn'] at d
 have tc:=t.ld
 rw[<-natDegree_mul (udS _) t.ln,<-t.lu] at tc
 rw[natDegree_mul (pow_ne_zero _ (udS _)) cn',natDegree_pow,loc_deg,
  show (peaks D).card=D.n3 by unfold peaks n3;congr 1,loc_deg (low D),low_card] at deg
 unfold wY at tc
 clear * - tc load deg d
 omega
theorem xYe (hard:f.Hard) (z:K) (hz:z∈S)
 (gr:IsCoprime (p.r z) (Ndom*p.q0)):
 ∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (Ndom*p.q0)->
 (u0.natDegree+2*(p.r z).natDegree<=206520/\
  u0.natDegree+2*(p.r z).natDegree<=(denominator (f.a z)).natDegree)/\3*(p.r z).natDegree+(j.h z).natDegree<=477703/\(j.h z).natDegree<=272718/\
 (∀K0:ℕ,K0+170954<=(f.a z).natDegree->
  K0+(denominator (f.a z)).natDegree=(f.a z).natDegree->
  K0+f.weR<=112561/\2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0<=688606)/\
 2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.weR<=1303899/\
 2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree<=1527159:=by
 intro u0 a0 e0 cop0
 have denLo:=hard.1 z hz
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z hz
 have paid:=p.xYeCost z hz gr s bn a b c u0 a0 e0 cop0
 have hj:=j.hdeg2 rich z hz D a b c
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨overall,⟨strong,strong₂⟩,fund,short,gap,simul,root,extra⟩:=cap
 rw[<-a] at fund gap
 have dc:=(degABC D).1
 rw[<-a] at dc
 have dcap:=Twin.unP _ D.ucc
 rw[<-a] at dcap
 have dcDen:(denominator (f.a z)).natDegree<=cost D:=by omega
 unfold weR
 clear*-lowd paid dc strong strong₂ short hh hj overall fund gap extra denLo dcDen
 have hsub:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 have nn:=Nat.zero_le D.n0
 have mn:=Nat.zero_le D.n1
 have vn:=Nat.zero_le D.n3
 have un:=Nat.zero_le u0.natDegree
 have ff:=fund.1
 refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
 ·linarith only [paid,short,nn,mn,vn]
 ·rcases fund.2 with step|step <;> linarith only [paid,short,gap,step,mn,vn]
 ·linarith only [paid,hj,hh,extra,denLo,dcDen,nn,vn,un]
 ·linarith only [lowd,strong,hj,hh]
 ·intro k ka kd
  rw[hsub]
  constructor
  ·clear * - kd dc gap;omega
  rcases fund.2 with step|step
  ·linarith only [paid,dc,short,hj,hh,gap,step,kd,mn,vn,un]
  linarith only [paid,dc,hj,hh,gap,extra,step,kd,nn,vn,un]
 ·rw[hsub]
  linarith only [paid,dc,strong₂,short,hj,hh,ff,dcDen,nn,un]
 linarith only [paid,dc,short,hj,hh,overall,ff,dcDen,nn,un]
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
section
structure Good (z:K):Prop where
 mem:z∈S
 cop:IsCoprime (p.r z) f.H
 rn:p.r z≠0
 copq:IsCoprime (p.r z) (Ndom*p.q0)
 rem60:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (Ndom*p.q0)->
  u0.natDegree+2*(p.r z).natDegree<=206520
 rg:2*(p.r z).natDegree<=206520
 hr:3*(p.r z).natDegree+(j.h z).natDegree<=477703
 hw:(j.h z).natDegree<=272718
 usJ:(j.h z).natDegree+f.H.natDegree<=2257309
 fund53:∀K0:ℕ,K0+170954<=(f.a z).natDegree->
  K0+(denominator (f.a z)).natDegree=(f.a z).natDegree->
  K0+f.weR<=112561/\2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0<=688606
 bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.weR<=
  1122037+(denominator (f.a z)).natDegree
 bg72:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.weR<=
  1048577+(denominator (f.a z)).natDegree\/
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.weR<=
   3456936+7*(denominator (f.a z)).natDegree
 wij:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.weR<=1303899/\
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree<=1527159
 aa51:(f.a z).natDegree+f.weR<=373008
 cc51:(f.c z).natDegree+f.weR<=4567308
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3685666<=2*f.H.natDegree
 pp:2*(f.a z).natDegree+5535021<=3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=373008
 py:j.P.natDegree+(j.h z).natDegree+f.weR<=(2097148+f.wmC)
 pw:j.P.natDegree+(j.h z).natDegree<=2470156
 aa71:4*((f.a z).natDegree+f.weR)+f.weR<=1048577+(denominator (f.a z)).natDegree\/
  16*((f.a z).natDegree+f.weR)+f.weR<=3456936+7*(denominator (f.a z)).natDegree
 cc70:∀y∈S,(f.c y).natDegree+2*f.weR+(Twin.core47 (f.a z)).natDegree<=4618867
 bg75:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=112561+(denominator (f.a z)).natDegree
 cc75:∀y∈S,(f.c y).natDegree+f.weR<=4306861+(denominator (f.a z)).natDegree
 remDen:∀u0 a0:K[X],j.h z=a0*u0->IsCoprime u0 (Ndom*p.q0)->
  u0.natDegree+2*(p.r z).natDegree<=(denominator (f.a z)).natDegree
 spanB:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.weR<=f.wmC
theorem gd:p.g.natDegree<=373008:=by
 by_cases n:j.B₀=0
 ·have u:p.r₀=0:=sq_eq_zero_iff.mp
   ((mul_eq_zero.mp (p.e0.symm.trans n)).resolve_left p.gn)
  have v:j.B₁≠0:=by
   intro h
   have m:=sq_eq_zero_iff.mp ((mul_eq_zero.mp (p.e1.symm.trans h)).resolve_left p.gn)
   have:=p.cop
   rw[u,m] at this
   exact this.isUnit_of_dvd (dvd_zero _)|>.ne_zero rfl
  exact (natDegree_le_of_dvd ⟨_,p.e1⟩ v).trans j.b1d
 exact (natDegree_le_of_dvd ⟨_,p.e0⟩ n).trans j.b0d
theorem qn:p.q0≠0:=by
 intro e
 obtain ⟨T,te⟩:=(uiP _).mp e
 have d:f.H∣T^2:=by rw[<-te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have div:f.H∣j.A*p.g:=by
  apply (mul_dvd_mul_iff_left f.hn).mp
  rw[show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,<-sq]
  exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp d) 2
 have cap:=(natDegree_le_of_dvd div (mul_ne_zero j.an p.gn)).trans
  (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
 have:=f.hd
 omega
theorem zS7 (hq:q=1\/q=2) {y z:K} (h:y≠z):IsCoprime (p.r y) (p.r z):=by
 have unit:=uoh hq h
 have en:IsUnit (x q y-x q z):=by
  have e:(x q y-x q z)^2=zc47 q y-zc47 q z:=by
   rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rfl
  rw[<-e,sq] at unit
  exact isUnit_of_mul_isUnit_left unit
 exact udK.uAcl p.cop en
theorem clean (hq:q=1\/q=2) (T:Finset K) (u:K[X]) (un:u≠0):
 ∃ U⊆T,T.card<=U.card+u.natDegree/\∀ z∈U,IsCoprime (p.r z) u:=by
 have good {z y:K} (h:z≠y) {X₀:K[X]} (_d:X₀∣u)
  (z0:X₀∣p.r z) (y0:X₀∣p.r y):=(p.zS7 hq h).isUnit_of_dvd' z0 y0
 obtain ⟨U,sub,sz,e⟩:=udK.uAwL un p.r T good
 exact ⟨U,sub,sz,fun z hz=>(e z hz).symm⟩
theorem xW5 (hard:f.Hard) (hq:q=1\/q=2):
 (S.filter fun z=>(min 2470156 ((2097148+f.wmC)-f.weR))< j.P.natDegree+(j.h z).natDegree).card<=3:=by
 let T:=S.filter fun z=>(min 2470156 ((2097148+f.wmC)-f.weR))< j.P.natDegree+(j.h z).natDegree
 by_contra! h
 change 3< T.card at h
 obtain ⟨z,hz,maxh⟩:=Finset.exists_min_image T (fun x=>(j.h x).natDegree)
  (Finset.card_pos.mp (by omega:0< T.card))
 have n:j.P≠0:=by
  intro e
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hz
  rw[e,natDegree_zero] at v
  have w:=f.ad z u
  rw[j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
  have:=f.hd
  have:=f.zjA
  unfold weR at v
  omega
 have cap (y:K) (hy:y∈T):
  (ugz (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree<=f.H.natDegree+(min 2470156 ((2097148+f.wmC)-f.weR))-(j.h z).natDegree:=by
  have u:=(Finset.mem_filter.mp hy).1
  obtain ⟨_,_,rich,rt⟩:=hard
  obtain ⟨_,D,s,_,_,cy,h,cap,_,_⟩:=rt y u
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have c:=(degABC D).2.2
  rw[<-cy] at c
  norm_num[wY] at c
  have:=cap.1
  have capS:=f.zjs (D:=D) (by unfold weR;omega)
   cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2
  unfold weR at capS ⊢
  have eq:ugz (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0=j.Pz y:=by unfold ugz Pz;ring
  rw[eq]
  by_cases v:j.Pz y=0
  ·simp[v]
  rw[show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
  have:=maxh y hy
  omega
 have d:=(uwj hq (by omega:4<=T.card) cap).2.1
 rw[natDegree_mul f.hn n] at d
 have:=f.hd
 have:=(Finset.mem_filter.mp hz).2
 omega
end
section
theorem xbN (hard:f.Hard) (hq:q=1\/q=2) (hs:70000000<=S.card):
 ∃ U:Finset K,S.card<=U.card+10000000/\∀z∈U,p.Good z:=by
 obtain ⟨U,sub,sz,gr⟩:=p.clean hq S _ (mul_ne_zero ndomN p.qn)
 let B:=S.filter fun z=>(min 2470156 ((2097148+f.wmC)-f.weR))< j.P.natDegree+(j.h z).natDegree
 refine ⟨U \ B,?_,?_⟩
 ·have bc:B.card<=3:=xW5 (j:=j) hard hq
  have gh:U.card<=(U \ B).card+B.card:=Finset.card_le_card_sdiff_add_card
  have qd:p.q0.natDegree<=_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
  have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add udu.le qd)
  omega
 intro z hz
 obtain ⟨u,v⟩:=Finset.mem_sdiff.mp hz
 have t:=sub u
 have all:=p.xYe hard z t (gr z u)
 obtain ⟨⟨rg,_⟩,hr,hw,fund,pay⟩:=all 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,_,other71⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨rich.l,rich.hl.symm⟩
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5535021<=3*f.H.natDegree:=by
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[a]
  have:=cap.2.1
  have:=cap.1
  have:=cap.2.2.1.1
  have aD:=(degABC D).1
  have dD:=Twin.unP _ D.ucc
  omega
 have bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3685666<=2*f.H.natDegree:=by
  have:=f.hd
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have d:=(degABC D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have:=cap.2.1
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have a51:=(degABC D).1
 have c51:=(degABC D).2.2
 rw[<-a] at a51
 rw[<-c] at c51
 unfold wY at c51
 have b51:=cap.1
 have usJ:(j.h z).natDegree+f.H.natDegree<=2257309:=by
  have hj:=j.hdeg2 rich z t D a b c
  have:=cap.2.1
  have:=cap.1
  omega
 have bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.weR<=
  1122037+(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1.1
  rw[<-a] at cc
  unfold weR
  omega
 have bg72:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.weR<=
  1048577+(denominator (f.a z)).natDegree\/
  16*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.weR<=
   3456936+7*(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1.2
  rw[<-a] at cc
  unfold weR
  clear*-hh d cc
  omega
 have gap75:=cap.2.2.2.2.1
 rw[<-a] at gap75
 have bg75:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree<=112561+(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  clear*-hh d gap75
  omega
 have cc75:∀y∈S,(f.c y).natDegree+f.weR<=4306861+(denominator (f.a z)).natDegree:=by
  intro y hy
  have:=other71 y hy
  unfold weR
  omega
 have lim:j.P.natDegree+(j.h z).natDegree<=min 2470156 ((2097148+f.wmC)-f.weR):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have spanB:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.weR<=f.wmC:=by
  have d:=(degABC D).2.1
  rw[<-b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have span:=f.zjs (D:=D) (by unfold weR;omega)
   cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2
  unfold weR at span ⊢
  omega
 have:=f.hd
 have:=f.zjA
 unfold weR at lim
 refine ⟨t,cp,rn,gr z u,fun _ _ a b=>(all _ _ a b).1.1,rg,hr,hw,usJ,fund,bg53,bg72,pay,
  by unfold weR;clear * - a51 hh b51;omega,by unfold weR;clear * - c51 hh b51;omega,
  bg2,pp,bd,by unfold weR;clear * - lim this;omega,by clear * - lim;omega,?_,?_,bg75,cc75,fun _ _ a b=>(all _ _ a b).1.2,spanB⟩
 ·have capA:=cap.2.2.1.2
  rw[<-a] at capA
  unfold weR
  omega
 intro y hy
 have uAcn:=other71 y hy
 have fee:=cap.2.2.1.2
 have gap:=cap.2.2.2.2
 rw[<-a] at fee gap
 have eq:=Twin.unP _ (f.an z t)
 unfold weR
 clear*-fee gap eq uAcn a51 hh
 rcases fee with u|u<;>omega
def xh (z:K):=j.h z*p.r z
def d (z y:K):=(p.xh z*p.xh y).derivative
def wt (z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
theorem dd (z y:K):(p.d z y).natDegree<=(j.h z).natDegree+(p.r z).natDegree+
 ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z:K} (hz:p.Good z):(p.xh z).natDegree<=278116:=by
 have span:=hz.spanB
 have top:=f.zjA.2.1
 have joint:=hz.usJ
 unfold weR at span
 apply natDegree_mul_le.trans
 clear * - span top joint
 omega
theorem Ld {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree<=1421582:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg
 omega
theorem Ld51 {z:K} (hz:p.Good z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+652502<=f.H.natDegree:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have a:=hz.py
 have b:=hz.spanB
 have span:=f.zjA.2.1
 have h:=f.hu
 unfold weR at a b
 omega
end
end Pencil
end LinearJet
end
end ubr
end
section
set_option maxHeartbeats 1950000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
theorem u7Z (hard:f.Hard) {z:K} (hz:p.Good z):
 (f.a z).natDegree+2*f.weR<=396076/\
 (f.c z).natDegree+2*f.weR<=4590376/\
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.weR<=f.wmC:=by
 obtain ⟨_,_,_,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,_⟩:=rt z hz.mem
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[<-a] at a1
 rw[<-c] at c1
 rw[<-b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 have:=cap.2.1
 have:=cap.1
 unfold wY at b1 c1
 have capS:=f.zjs (D:=D) (by unfold weR;omega)
  cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2
 unfold weR at capS ⊢
 omega
theorem ld60 (hard:f.Hard) {z:K} (hz:p.Good z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.weR<=(1048574+f.wmC):=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=hz.py
 have:=(p.u7Z hard hz).2.2
 omega
theorem FLl (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  3*(j.h z).natDegree<=363879+3*f.weR+B.natDegree/\
  100*u.natDegree<=8152559+72*f.weR/\
  (f.a z).natDegree+3*u.natDegree+4*f.wmC<=2097100+f.weR+f.roots52.natDegree/\
  (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3*u.natDegree+4*f.wmC<=2097098+2*f.weR+f.roots52.natDegree/\
  (f.c z).natDegree+3*u.natDegree+4*f.wmC<=6291400+f.weR+f.roots52.natDegree:=by
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,forced,_⟩:=rt z hz.mem
 have nn:B*u≠0:=eu ▸ j.hn z hz.mem
 have eqh:=congrArg natDegree eu
 rw[natDegree_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)] at eqh
 have du:u∣D.f1.eval D.P:=by
  rw[fp_eq,<-a,<-b,<-c,j.ea z hz.mem,j.eb z hz.mem,j.ec z hz.mem,eu]
  refine ⟨B*(j.A*D.P^4+f.H*(j.B₀+zc47 q z*j.B₁)*D.P^2+
   (j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁)),by ring⟩
 obtain ⟨R,er⟩:=du
 have nr:u*R≠0:=by rw[<-er];exact D.u0K
 have val (i:I) (hi:i∈D.Az):(X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣R:=by
  have g:=D.uABc i hi
  rw[er] at g
  have co:IsCoprime (X-C (BinaryIRSProfile.domain i)) u:=
   cop.of_mul_right_left.symm.of_isCoprime_of_dvd_left
    (show X-C (BinaryIRSProfile.domain i)∣Ndom by rw[show Ndom=loc Finset.univ by unfold Ndom;rfl];exact loc_factor i _ (Finset.mem_univ _))
  exact co.pow_left.dvd_of_dvd_mul_left g
 have ld:=utE D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
  R (right_ne_zero_of_mul nr) _ val
 have sa:D.a1+3*D.a2+5*D.a3<=R.natDegree:=by
  have e:D.a1+3*D.a2+5*D.a3=
   ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3<=D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[e];apply le_trans _ ld;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 have charge:u.natDegree+235920+2*D.n3<=cost D+3*D.n0+2*D.n1:=by
  have top:=D.uAGb
  rw[er,natDegree_mul (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)] at top
  have sz:1476740<=D.Az.card:=D.hAz_card
  have cnt:=D.u9z
  have lim:=D.a_le_n
  clear*-sa top sz cnt lim forced
  unfold cost wY at *
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,uk0]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have hj:=j.hdeg2 rich z hz.mem D a b c
 have paid:=p.xYeCost z hz.mem hz.copq s bn a b c u B eu cop
 obtain ⟨overall,⟨strong,strong₂⟩,fund,short,gap,simul,root,extra⟩:=cap
 have l:f.weR=D.n0+D.n1:=by unfold weR;omega
 rw[l]
 have capS:=f.zjA.2.1
 have wuw:=f.qns
 rw[l,root] at wuw
 have dcDen:(denominator (D.gj 2)).natDegree<=cost D:=by
  have aa:=(degABC D).1
  have dd:=Twin.unP _ D.ucc
  clear * - aa dd
  omega
 have nn:=Nat.zero_le D.n0
 have vn:=Nat.zero_le D.n3
 have rn:=Nat.zero_le (p.r z).natDegree
 have joint:cost D+3*u.natDegree+4*f.wmC<=2097100+(D.n0+D.n1)+f.roots52.natDegree:=by
  rw[root]
  rcases fund.2 with step|step <;>
   linarith only [paid,extra,dcDen,charge,wuw,step,vn,nn,rn]
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[<-a] at a1
 rw[<-c] at c1
 rw[<-b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 unfold wY at b1 c1
 refine ⟨?_,?_,?_,?_,?_⟩
 ·linarith only [paid,strong₂,hj,hh,extra,charge,eqh,nn,rn]
 ·linarith only [short,extra,charge,nn,vn]
 ·clear * - a1 joint;omega
 ·clear * - hh b1 joint;omega
 clear * - c1 joint;omega
theorem Fko (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  3*(j.h z).natDegree<=363879+3*f.weR+B.natDegree/\
  100*u.natDegree<=8152559+72*f.weR:=by
 have q:=p.FLl hard hz B u eu cop
 exact ⟨q.1,q.2.1⟩
private theorem uDHl {H B N T J:K[X]} (hs:Squarefree H) (nb:B≠0)
 (bt:B^2∣T) (bn:∀D:K[X],D∣H->D∣B->B*D^2∣H*N)
 (m:K[X]) (hit:N^2+T^2*m^2=H^2*J):B^2∣J:=by
 letI:NormalizedGCDMonoid K[X]:=Classical.choice inferInstance
 let D:=GCDMonoid.gcd H B
 let A:=H/D
 let C₀:=B/D
 have dh:D∣H:=GCDMonoid.gcd_dvd_left _ _
 have db:D∣B:=GCDMonoid.gcd_dvd_right _ _
 have dn:D≠0:=ne_zero_of_dvd_ne_zero nb db
 have eh:H=D*A:=(EuclideanDomain.mul_div_cancel' dn dh).symm
 have eb:B=D*C₀:=(EuclideanDomain.mul_div_cancel' dn db).symm
 have cp:IsCoprime A C₀:=isCoprime_div_gcd_div_gcd nb
 have sd:Squarefree (D*A):=eh ▸ hs
 have ad:IsCoprime A D:=(squarefree_mul_iff.mp sd).1.symm.isCoprime
 have ab:IsCoprime A B:=by rw[eb];exact ad.mul_right cp
 have vn:B*D∣N:=by
  have v:=bn D dh db
  rw[eh,show B*D^2=D*(B*D) by ring,mul_assoc D A N] at v
  exact (ab.mul_right ad).symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left dn).mp v)
 have vt:B*D∣T:=(show B*D∣B^2 by rw[sq];exact mul_dvd_mul_left _ db).trans bt
 have q:(B*D)^2∣H^2*J:=by
  rw[<-hit]
  exact dvd_add (pow_dvd_pow_of_dvd vn _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd vt _) _)
 rw[eh,mul_comm B D,mul_pow,mul_pow,mul_assoc (D^2) (A^2) J] at q
 have qa:B^2∣A^2*J:=(mul_dvd_mul_iff_left (pow_ne_zero 2 dn)).mp q
 exact ab.symm.pow_left.pow_right.dvd_of_dvd_mul_left qa
private theorem uCRk {B T J P:K[X]} (bt:B^2∣T) (bj:B^2∣J) (m A H C:K[X])
 (ph:P∣H) (pm:P∣B*m) (pc:P∣B*C):
 B^4*P∣T^4*m+A*H*J^2+C*T^2*J:=by
 obtain ⟨t,et⟩:=bt
 obtain ⟨j,ej⟩:=bj
 rw[et,ej]
 refine dvd_add (dvd_add ?_ ?_) ?_
 ·rw[show (B^2*t)^4*m=B^4*((B*m)*(B^3*t^4)) by ring]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left pm _)
 ·rw[show A*H*(B^2*j)^2=B^4*(H*(A*j^2)) by ring]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left ph _)
 rw[show C*(B^2*t)^2*(B^2*j)=B^4*((B*C)*(B*t^2*j)) by ring]
 exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left pc _)
theorem uDLz (hard:f.Hard) {z:K} (hz:p.Good z) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree+f.weR<=(1048580+f.wmC)+(j.h z).natDegree)
 (td:T.natDegree+f.weR<=f.wmC+(j.h z).natDegree)
 (B u:K[X]) (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0))
 (bt:B^2∣T) (bn:∀D:K[X],D∣f.H->D∣B->B*D^2∣f.H*N) (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[<-e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
 have F:N^4=T^4*(f.msg z)^4+f.H^4*J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul N,E,add_pow_char _ _ 2];ring
 obtain ⟨m,me⟩:=j.local_eq z
 let W:=j.A*N^4+f.H*j.B z*T^2*N^2+j.Pz z*T^4
 let R:=T^4*m+j.A*f.H*J^2+j.B z*T^2*J
 have dvd:W=f.H^3*R:=by
  unfold W R
  rw[F,E]
  linear_combination T^4*me
 have nb:B≠0:=left_ne_zero_of_mul (eu ▸ j.hn z hz.mem:B*u≠0)
 have bj:B^2∣J:=uDHl f.hs nb bt bn (f.msg z) e
 have ph:=f.rootsHigh64 z hz.mem
 have pr:f.roots52∣Ndom:=by
  obtain ⟨_,_,rich,_⟩:=hard
  exact ph.trans ⟨rich.l,rich.hl.symm⟩
 have cp:=(cop.of_mul_right_left.of_isCoprime_of_dvd_right pr).symm
 have pm:f.roots52∣B*m:=by
  have fit:=f.fit67 z hz.mem
  rw[j.ea z hz.mem,j.eb z hz.mem,j.ec z hz.mem] at fit
  have fac:f.H^3*f.roots52^2∣f.H^3*(u*(B*m)):=by
   convert fit using 1
   rw[eu]
   unfold LinearJet.B Pz msg at me
   linear_combination -B*u*me
  exact cp.dvd_of_dvd_mul_left ((dvd_pow_self _ (by decide:2≠0)).trans
   ((mul_dvd_mul_iff_left (pow_ne_zero _ f.hn)).mp fac))
 have pc:f.roots52∣B*j.B z:=by
  have hit:=(f.rootRows52 z hz.mem).2.1
  rw[j.eb z hz.mem,eu] at hit
  apply cp.dvd_of_dvd_mul_left
  rw[mul_left_comm u B,<-mul_assoc]
  exact (dvd_pow_self _ (by decide:2≠0)).trans hit
 have br:B^4*f.roots52∣R:=uCRk bt bj m j.A f.H (j.B z) ph pm pc
 have n:W≠0:=by
  intro w
  apply f.noRoot z hz.mem N T tn
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,show f.c z=j.h z*j.Pz z from j.ec z hz.mem]
  unfold W at w
  linear_combination j.h z*w
 have d:f.H^3*(B^4*f.roots52)∣W:=by rw[dvd];exact mul_dvd_mul_left _ br
 have top:=natDegree_le_of_dvd d n
 have pn:=ne_zero_of_dvd_ne_zero f.hn ph
 rw[natDegree_mul (pow_ne_zero _ f.hn) (mul_ne_zero (pow_ne_zero _ nb) pn),
  natDegree_mul (pow_ne_zero _ nb) pn,natDegree_pow,natDegree_pow] at top
 obtain ⟨_,_,jointA,jointB,jointC⟩:=p.FLl hard hz B u eu cop
 have eu':(j.h z).natDegree=B.natDegree+u.natDegree:=by
  have ne:B*u≠0:=eu ▸ j.hn z hz.mem
  rw[eu,natDegree_mul nb (right_ne_zero_of_mul ne)]
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.weR=2097152:=by unfold weR;omega
 rw[j.ea z hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at jointA
 have a:2*(j.A*N^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have b:2*(f.H*j.B z*T^2*N^2).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have b0:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at b0
  rw[<-p.r2] at b0
  rw[natDegree_pow] at d h
  omega
 have c:2*(j.Pz z*T^4).natDegree<6*f.H.natDegree+8*B.natDegree+2*f.roots52.natDegree:=by
  by_cases v:j.Pz z=0
  ·simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z hz.mem,natDegree_mul (j.hn z hz.mem) v] at jointC
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have d1:=natDegree_add_le (j.A*N^4) (f.H*j.B z*T^2*N^2)
 have d2:=natDegree_add_le (j.A*N^4+f.H*j.B z*T^2*N^2) (j.Pz z*T^4)
 unfold W at top
 omega
end Pencil
end LinearJet
end
end ubr
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinPiece60
end
section
section UnitLinScale60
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
section
theorem hsq (V U:K[X]) (h:f.H∣V):f.H^2∣(f.H*U*V).derivative:=by
 obtain ⟨W,e⟩:=h
 rw[e,show f.H*U*(f.H*W)=f.H^2*(U*W) by ring,derivative_mul,
  uc9,zero_mul,zero_add]
 exact dvd_mul_right _ _
section
structure Kept (z:K) where
 good:p.Good z
 M:K[X]
 md:M.natDegree+2*(p.r z).natDegree+(1048580-f.wmC)<=2*f.H.natDegree
 hit:f.H^2∣M+(f.H*p.g*j.h z*f.msg z).derivative
theorem keep (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+(1048580-f.wmC)<=2*f.H.natDegree) (z:K) (hz:p.Good z) (dvd:(p.r z)^2∣r.M1 z):
 Nonempty (p.Kept z):=by
 obtain ⟨M,eq⟩:=dvd
 refine ⟨hz,M,?_,?_⟩
 ·by_cases n:M=0
  ·rw[n,natDegree_zero]
   have:=hz.rg
   have:=f.hd
   omega
  have d:=md z hz.mem
  rw[eq,natDegree_mul (pow_ne_zero _ hz.rn) n,natDegree_pow] at d
  omega
 ·have e:=r.m1 z hz.mem
  rw[eq,p.br z hz.mem,show f.H*(j.h z*p.g*p.r z^2)*f.msg z=
   (p.r z)^2*(f.H*p.g*j.h z*f.msg z) by ring,derivative_mul,
   uc9,zero_mul,zero_add,<-mul_add] at e
  exact (hz.cop.symm.pow).dvd_of_dvd_mul_left e
def ofs (z y:K):=(x q z+x q y)*p.L
theorem xmh (z y:K):(p.ofs z y).natDegree<=p.L.natDegree:=by
 unfold ofs x
 apply natDegree_mul_le.trans
 rw[<-map_add,natDegree_C,zero_add]
theorem qud (z y:K):
 f.H∣p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y:=by
 convert dvd_mul_of_dvd_right p.hit (x q z+x q y) using 1
 unfold ofs Pencil.r msg x
 linear_combination p.g*(p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
  CharTwo.two_eq_zero (R:=K[X])
def pair {z y:K} (a:p.Kept z) (b:p.Kept y):=
 p.xh y*a.M+p.xh z*b.M+(f.H*j.h z*j.h y*p.ofs z y).derivative
theorem qOw {z y:K} (a:p.Kept z) (b:p.Kept y):
 f.H^2∣p.pair a b+f.H*(p.g*((p.xh y).derivative*j.h z*f.msg z+
  (p.xh z).derivative*j.h y*f.msg y)):=by
 have v:=hsq (f:=f) _ (j.h z*j.h y) (p.qud z y)
 rw[show f.H*(j.h z*j.h y)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
  p.xh y*(f.H*p.g*j.h z*f.msg z)+p.xh z*(f.H*p.g*j.h y*f.msg y)+f.H*j.h z*j.h y*p.ofs z y
  by unfold xh;ring,derivative_add,derivative_add,
  derivative_mul (f:=p.xh y),derivative_mul (f:=p.xh z)] at v
 have d:=dvd_add (dvd_mul_of_dvd_right a.hit (p.xh y))
  (dvd_mul_of_dvd_right b.hit (p.xh z))
 convert dvd_sub v d using 1
 unfold pair
 linear_combination (p.xh y*a.M+p.xh z*b.M)*CharTwo.two_eq_zero (R:=K[X])
theorem qLF {z y:K} (a:p.Kept z) (b:p.Kept y):
 ∃Q:K[X],p.pair a b=f.H*Q/\
  f.H∣(p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y)+p.g*p.d z y*f.msg z:=by
 have e:=p.qOw a b
 obtain ⟨Q,eq⟩:=(dvd_add_left (dvd_mul_right f.H _)).mp
  ((dvd_pow_self _ (by decide:2≠0)).trans e)
 rw[eq,<-mul_add,sq] at e
 have d:=(mul_dvd_mul_iff_left f.hn).mp e
 refine ⟨Q,eq,?_⟩
 convert dvd_add (dvd_mul_of_dvd_right d (p.r z))
  (dvd_mul_of_dvd_right (p.qud z y) ((p.xh z).derivative*j.h y)) using 1
 rw[Pencil.d,derivative_mul]
 have h:p.xh z=j.h z*p.r z:=rfl
 have h2:p.xh y=j.h y*p.r y:=rfl
 unfold xh
 linear_combination -(p.g*p.r z*(j.h z*p.r z).derivative*j.h y*f.msg y)*
  CharTwo.two_eq_zero (R:=K[X])
end
section
private theorem uBgT (U V R:K[X]):
 R*(U*V).derivative+(U*R).derivative*V=U*(V*R).derivative:=by
 simp only [derivative_mul]
 linear_combination (U.derivative*V*R)*CharTwo.two_eq_zero (R:=K[X])
private theorem xjh {D H B:K[X]} (dh:D∣H) (db:D∣B) (P:K[X]):
 D^2∣(H*B*P).derivative:=by
 obtain ⟨h,rfl⟩:=dh
 obtain ⟨b,rfl⟩:=db
 rw[show D*h*(D*b)*P=D^2*(h*b*P) by ring,derivative_mul,show (D^2).derivative=0 by rw[derivative_pow];simp [CharTwo.two_eq_zero],zero_mul,zero_add]
 exact dvd_mul_right _ _
private theorem uCdZ {H B M N U V F G Q R S O:K[X]}
 (a:H^2∣M+(H*B*F).derivative) (b:H^2∣N+(H*B*G).derivative)
 (eq:B*V*S*M+B*U*R*N+(H*(B*U)*(B*V)*O).derivative=H*Q)
 (D:K[X]) (dh:D∣H) (db:D∣B):
 B*D^2∣H*(R*Q+(B*U*R).derivative*(B*V)*O):=by
 have mm:D^2∣M:=(dvd_add_left (xjh dh db F)).mp ((pow_dvd_pow_of_dvd dh _).trans a)
 have nn:D^2∣N:=(dvd_add_left (xjh dh db G)).mp ((pow_dvd_pow_of_dvd dh _).trans b)
 have eq1:H*(R*Q+(B*U*R).derivative*(B*V)*O)=
  B*(R*V*S*M+R*U*R*N)+
  (R*((B*U)*(H*(B*V)*O)).derivative+(B*U*R).derivative*(H*(B*V)*O)):=by
  rw[show (B*U)*(H*(B*V)*O)=H*(B*U)*(B*V)*O by ring]
  linear_combination -R*eq
 rw[eq1,uBgT,show H*(B*V)*O*R=H*B*(V*O*R) by ring]
 exact dvd_add (mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_right nn _)))
  (mul_dvd_mul (dvd_mul_right _ _) (xjh dh db _))
theorem qkY (hard:f.Hard) {z y:K} (a:p.Kept z) (b:p.Kept y) (same:(p.r z).natDegree=(p.r y).natDegree)
 (less:(j.h y).natDegree<=(j.h z).natDegree)
 (B u v:K[X]) (eu:j.h z=B*u) (ev:j.h y=B*v) (cop:IsCoprime u (Ndom*p.q0)):
  p.d z y=0:=by
 by_contra ng
 obtain ⟨Q,eq,hit⟩:=p.qLF a b
 let V:=p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y
 let W:=p.g*p.d z y
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.weR=2097152:=by unfold weR;omega
 have lim75:=f.zjA
 have bg:=(p.u7Z hard a.good).2.2
 have ld:=p.ld60 hard a.good
 have od:=p.xmh z y
 have wd:W.natDegree+f.weR<=f.wmC+(j.h z).natDegree:=by
  have ww:W.natDegree<=_:=natDegree_mul_le.trans (Nat.add_le_add (le_refl p.g.natDegree) (p.dd z y))
  omega
 have vd:V.natDegree+f.weR<=(1048580+f.wmC)+(j.h z).natDegree:=by
  apply Nat.add_le_of_le_sub (by omega)
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·by_cases n:Q=0
   ·simp[n]
   have h:=(natDegree_add_le _ _).trans (max_le_max
    ((natDegree_add_le _ _).trans (max_le_max
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h y) (q:=p.r y)) (le_refl a.M.natDegree)))
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=j.h z) (q:=p.r z)) (le_refl b.M.natDegree)))))
    ((natDegree_derivative_le (f.H*j.h z*j.h y*p.ofs z y)).trans ((Nat.sub_le _ _).trans
     (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add natDegree_mul_le (le_refl _))) od)))))
   change (p.pair a b).natDegree<=_ at h
   rw[eq,natDegree_mul f.hn n] at h
   have:=a.md
   have:=b.md
   apply natDegree_mul_le.trans
   omega
  ·apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add ((natDegree_derivative_le (p.xh z)).trans
     ((Nat.sub_le _ _).trans (natDegree_mul_le (p:=j.h z) (q:=p.r z)))) (le_refl _))) od)).trans
   omega
 have dv:=pow_dvd_pow_of_dvd hit 2
 rw[add_pow_char _ _ 2,mul_pow W] at dv
 have bt:B^2∣W:=by
  apply dvd_mul_of_dvd_right
  unfold d xh
  rw[eu,ev,show B*u*p.r z*(B*v*p.r y)=B^2*(u*p.r z*(v*p.r y)) by ring,
   derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have bn:∀D:K[X],D∣f.H->D∣B->B*D^2∣f.H*V:=by
  unfold V xh
  rw[eu,ev]
  apply uCdZ (M:=a.M) (N:=b.M) (S:=p.r y)
   (F:=p.g*u*f.msg z) (G:=p.g*v*f.msg y)
  ·have h:=a.hit
   rw[eu,show f.H*p.g*(B*u)*f.msg z=f.H*B*(p.g*u*f.msg z) by ring] at h
   exact h
  ·have h:=b.hit
   rw[ev,show f.H*p.g*(B*v)*f.msg y=f.H*B*(p.g*v*f.msg y) by ring] at h
   exact h
  ·rw[<-eq,pair,xh,xh,eu,ev]
 exact p.uDLz hard a.good V W (mul_ne_zero p.gn ng) vd wd B u eu cop bt bn dv
end
end
section
variable (u:K->K[X]) {A:K[X]}
def smxh (z:K):=u z*p.r z
def smd (z y:K):=(p.smxh u z*p.smxh u y).derivative
def smwt (z y:K):=(p.r z)^2*(p.r y)^2*p.smd u z y
def smw (z y t:K):=u z*p.smd u y t
theorem smdflat (z y:K):(p.smd u z y).derivative=0:=ukK _
theorem qdD (z y:K):(p.smwt u z y).derivative=0:=by
 simp[smwt,derivative_mul,p.smdflat,uc9]
theorem smdd (z y:K):(p.smd u z y).natDegree<=(u z).natDegree+(p.r z).natDegree+
 ((u y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem smwd (z y t:K):(p.smw u z y t).natDegree<=(u z).natDegree+
 ((u y).natDegree+(p.r y).natDegree+((u t).natDegree+(p.r t).natDegree)):=
 natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (p.smdd u y t))
theorem xVa {z y:K} (ez:j.h z=A*u z) (ey:j.h y=A*u y):p.d z y=A^2*p.smd u z y:=by
 unfold d xh
 rw[ez,ey,show A*u z*p.r z*(A*u y*p.r y)=A^2*(p.smxh u z*p.smxh u y) by unfold smxh;ring,
  derivative_mul,uc9,zero_mul,zero_add]
 rfl
theorem smwtd {z y:K} (hz:p.Good z) (hy:p.Good y)
 (ez:j.h z=A*u z) (ey:j.h y=A*u y) (cz:IsCoprime (u z) (Ndom*p.q0))
 (cy:IsCoprime (u y) (Ndom*p.q0)):(p.smwt u z y).natDegree<=619560:=by
 apply natDegree_mul_le.trans
 have d:=(natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
 rw[natDegree_pow,natDegree_pow] at d
 have:=hz.rem60 _ _ ez cz
 have:=hy.rem60 _ _ ey cy
 have:=p.smdd u z y
 omega
def qvJ (z y t:K):=p.smw u z y t+p.smw u y t z+p.smw u t z y
def qqR (z y t:K):=x q z*p.smw u z y t+x q y*p.smw u y t z+x q t*p.smw u t z y
def jT9 (z y t:K):=(p.r z)^2*(p.r y)^2*(p.r t)^2
theorem xwf (z y t:K):(p.jT9 z y t).derivative=0:=by
 simp[jT9,derivative_mul,uc9]
theorem uBAx (z y t:K):
 p.r₀*p.qvJ u z y t+p.r₁*p.qqR u z y t=0:=by
 have r:p.smxh u z*p.smd u y t+p.smxh u y*p.smd u t z+p.smxh u t*p.smd u z y=0:=by
  rw[smd,smd,smd,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (p.smxh u z*p.smxh u y*(p.smxh u t).derivative+
   p.smxh u y*p.smxh u t*(p.smxh u z).derivative+p.smxh u t*p.smxh u z*(p.smxh u y).derivative)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold qvJ qqR smw
 unfold smxh Pencil.r at r
 linear_combination r
theorem tri_b (z y t:K): ∃B:K[X],
 p.qvJ u z y t=p.r₁*B/\p.qqR u z y t=p.r₀*B:=by
 obtain ⟨u0,v,c⟩:=p.cop
 refine ⟨u0*p.qqR u z y t+v*p.qvJ u z y t,?_,?_⟩
 ·have h:=p.uBAx u z y t
  rw[show p.r₁*(u0*p.qqR u z y t+v*p.qvJ u z y t)=
   u0*(p.r₁*p.qqR u z y t)+v*p.r₁*p.qvJ u z y t by ring,
   (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)]
  linear_combination -p.qvJ u z y t*c
 ·have h:=p.uBAx u z y t
  rw[show p.r₀*(u0*p.qqR u z y t+v*p.qvJ u z y t)=
   v*(p.r₀*p.qvJ u z y t)+u0*p.r₀*p.qqR u z y t by ring,
   (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)]
  linear_combination -p.qqR u z y t*c
theorem jsw (z y t:K) {B:K[X]}
 (e:p.qvJ u z y t=p.r₁*B) (b:p.qqR u z y t=p.r₀*B):
 f.H∣p.g*(p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t)+B*p.L:=by
 convert dvd_mul_of_dvd_right p.hit B using 1
 have h:p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t=
  p.qvJ u z y t*f.Y0+p.qqR u z y t*f.Y1:=by
  unfold msg qvJ qqR x
  ring
 rw[h,e,b]
 ring
theorem qMK (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
 (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
 (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0)) {B:K[X]}
 (e:p.qvJ u z y t=p.r₁*B) (b:p.qqR u z y t=p.r₀*B):
 (p.jT9 z y t*(f.H*(A*B)*p.L).derivative).natDegree<2*f.H.natDegree:=by
 have hd:=f.hd
 by_cases n:B=0
 ·rw[n,mul_zero,mul_zero,zero_mul,map_zero,mul_zero,natDegree_zero]
  omega
 let k:=max (max (p.smw u z y t).natDegree (p.smw u y t z).natDegree) (p.smw u t z y).natDegree
 have ed:(p.qvJ u z y t).natDegree<=k:=
  (natDegree_add_le _ _).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
 have xd (a:K) (W:K[X]):(x q a*W).natDegree<=W.natDegree:=by
  apply natDegree_mul_le.trans
  rw[x,natDegree_C,zero_add]
 have fd:(p.qqR u z y t).natDegree<=k:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
   (max_le_max (xd _ _) (xd _ _))) (xd _ _))
 have rd (a:K) (ha:p.Good a):(p.r a).natDegree+B.natDegree<=k:=by
  rw[<-natDegree_mul ha.rn n,Pencil.r,add_mul,mul_assoc,<-e,<-b]
  exact (natDegree_add_le _ _).trans (max_le fd ((xd _ _).trans ed))
 have td:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
  (Nat.add_le_add (natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
   (le_refl ((p.r t)^2).natDegree))) ((natDegree_derivative_le (f.H*(A*B)*p.L)).trans
   ((Nat.sub_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) natDegree_mul_le)) (le_refl _))))))
 rw[natDegree_pow,natDegree_pow,natDegree_pow] at td
 apply lt_of_le_of_lt td
 have rem {a:K} (ha:p.Good a) (ea:j.h a=A*u a) (ca:IsCoprime (u a) (Ndom*p.q0)):
  p.L.natDegree+A.natDegree+(u a).natDegree+(p.r a).natDegree+652502<=f.H.natDegree/\
  (u a).natDegree+3*(p.r a).natDegree<=309780:=by
  have n:=j.hn a ha.mem
  rw[ea] at n
  have h:=p.Ld51 ha
  rw[ea,natDegree_mul (left_ne_zero_of_mul n) (right_ne_zero_of_mul n)] at h
  have:=ha.rem60 _ _ ea ca
  omega
 have:=rem hz ez cz
 have:=rem hy ey cy
 have:=rem ht et ct
 have:=p.smwd u z y t
 have:=p.smwd u y t z
 have:=p.smwd u t z y
 have dz:=rd z hz
 have dy:=rd y hy
 have dt:=rd t ht
 unfold k at dz dy dt
 omega
theorem FLk (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+(1048580-f.wmC)<=2*f.H.natDegree) (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
 (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
 (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0)) {B:K[X]}
 (e:p.qvJ u z y t=p.r₁*B) (b:p.qqR u z y t=p.r₀*B):
 p.smwt u y t*r.M1 z+p.smwt u t z*r.M1 y+p.smwt u z y*r.M1 t+
 p.jT9 z y t*(f.H*(A*B)*p.L).derivative=0:=by
 let R:=p.jT9 z y t
 let m:=p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t
 have v:=hsq (f:=f) _ (A*R) (p.jsw u z y t e b)
 have f1:f.H*(A*R)*(p.g*m+B*p.L)=p.smwt u y t*(f.H*f.b z*f.msg z)+
  p.smwt u t z*(f.H*f.b y*f.msg y)+p.smwt u z y*(f.H*f.b t*f.msg t)+R*(f.H*(A*B)*p.L):=by
  rw[p.br z hz.mem,p.br y hy.mem,p.br t ht.mem,ez,ey,et]
  unfold smwt R m smw jT9
  ring
 change f.H^2∣(f.H*(A*R)*(p.g*m+B*p.L)).derivative at v
 have rf:R.derivative=0:=p.xwf _ _ _
 rw[f1,derivative_add,derivative_add,derivative_add,
  derivative_mul (f:=p.smwt u y t),derivative_mul (f:=p.smwt u t z),derivative_mul (f:=p.smwt u z y),
  p.qdD,p.qdD,p.qdD,derivative_mul (f:=R),rf] at v
 simp only[zero_mul,zero_add] at v
 have d:=dvd_add (dvd_add (dvd_mul_of_dvd_right (r.m1 z hz.mem) (p.smwt u y t))
  (dvd_mul_of_dvd_right (r.m1 y hy.mem) (p.smwt u t z)))
  (dvd_mul_of_dvd_right (r.m1 t ht.mem) (p.smwt u z y))
 have dd:f.H^2∣p.smwt u y t*r.M1 z+p.smwt u t z*r.M1 y+p.smwt u z y*r.M1 t+
  R*(f.H*(A*B)*p.L).derivative:=by
  convert dvd_sub v d using 1
  rw[sub_eq_add_neg,CharTwo.neg_eq]
  linear_combination -(p.smwt u y t*(f.H*f.b z*f.msg z).derivative+
   p.smwt u t z*(f.H*f.b y*f.msg y).derivative+
   p.smwt u z y*(f.H*f.b t*f.msg t).derivative)*CharTwo.two_eq_zero (R:=K[X])
 by_contra n
 have d2:=natDegree_le_of_dvd dd n
 rw[natDegree_pow] at d2
 have hd:=f.hd
 have step {a b c:K} (ha:p.Good a) (hb:p.Good b) (hc:p.Good c)
  (ea:j.h a=A*u a) (eb:j.h b=A*u b) (ca:IsCoprime (u a) (Ndom*p.q0))
  (cb:IsCoprime (u b) (Ndom*p.q0)):
  (p.smwt u a b*r.M1 c).natDegree<2*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  have:=p.smwtd u ha hb ea eb ca cb
  have:=md c hc.mem
  have:=f.zjA
  omega
 have h (u v:K[X]) (hu:u.natDegree<2*f.H.natDegree) (hv:v.natDegree<2*f.H.natDegree):
  (u+v).natDegree<2*f.H.natDegree:=lt_of_le_of_lt (natDegree_add_le u v) (max_lt hu hv)
 exact (not_lt_of_ge d2) (h _ _ (h _ _ (h _ _ (step hy ht hz ey et cy ct) (step ht hz hy et ez ct cz))
  (step hz hy ht ez ey cz cy)) (p.qMK u z y t hz hy ht ez ey et cz cy ct e b))
theorem xXc (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+(1048580-f.wmC)<=2*f.H.natDegree) (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
 (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
 (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0))
 (cop:IsCoprime (p.r z) (p.smwt u y t)):(p.r z)^2∣r.M1 z:=by
 obtain ⟨B,e,b⟩:=p.tri_b u z y t
 have eq:=p.FLk u r md z y t hz hy ht ez ey et cz cy ct e b
 rw[add_assoc,add_assoc] at eq
 apply cop.pow_left.dvd_of_dvd_mul_left
 rw[(eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
end
section
theorem uDKq (hq:q=1\/q=2) (U:Finset K):
 ∃V⊆U,U.card<=V.card+1/\∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=by
 rcases U.eq_empty_or_nonempty with h|h
 ·exact ⟨U,Finset.Subset.rfl,by omega,by simp[h]⟩
 obtain ⟨v,hv,m⟩:=Finset.exists_min_image U (fun z=>(p.r z).natDegree) h
 refine ⟨U.erase v,Finset.erase_subset _ _,?_,?_⟩
 ·rw[Finset.card_erase_of_mem hv];omega
 have cap (z:K) (hz:z∈U.erase v) (y:K):(p.r y).natDegree<=(p.r z).natDegree:=by
  obtain ⟨n,w⟩:=Finset.mem_erase.mp hz
  have unit:IsUnit (x q z-x q v):=by
   have e:(x q z-x q v)^2=zc47 q z-zc47 q v:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
    rfl
   have u:=uoh hq n
   rw[<-e,sq] at u
   exact isUnit_of_mul_isUnit_left u
  have d:p.r₁.natDegree<=(p.r z).natDegree:=by
   have h1:p.r z-p.r v=(x q z-x q v)*p.r₁:=by unfold Pencil.r;ring
   by_cases fn:p.r₁=0
   ·simp[fn]
   have eq:=natDegree_sub_le (p.r z) (p.r v)
   rw[h1,natDegree_mul unit.ne_zero fn] at eq
   have:=m z w
   omega
  rw[show p.r y=p.r z+(x q y-x q z)*p.r₁ by unfold Pencil.r;ring]
  apply (natDegree_add_le _ _).trans
  apply max_le (le_refl _)
  apply natDegree_mul_le.trans
  rwa [x,x,<-map_sub,natDegree_C,zero_add]
 exact fun z hz y hy=>le_antisymm (cap y hy z) (cap z hz y)
end
section
structure Strip (z y:K) where
 B:K[X]
 u:K->K[X]
 bn:B≠0
 ez:j.h z=B*u z
 ey:j.h y=B*u y
 rz:(u z).natDegree+2*(p.r z).natDegree<=206520
 ry:(u y).natDegree+2*(p.r y).natDegree<=206520
 nz:100*(u z).natDegree<=8152559+72*f.weR
 ny:100*(u y).natDegree<=8152559+72*f.weR
 cop:IsCoprime (p.r z) B
 dz:(u z).natDegree+2*(p.r z).natDegree<=(denominator (f.a z)).natDegree
structure zos where
 U:Finset K
 size:52000000<=U.card
 loss:S.card<=U.card+500000000
 good: ∀z∈U,p.Good z
 same: ∀z∈U,∀y∈U,(p.r z).natDegree=(p.r y).natDegree
 flat: ∀z∈U,∀y∈U,p.d z y=0
 strip:∀z∈U,∀y∈U,Nonempty (p.Strip z y)
theorem qKY (hard:f.Hard) (pa:udK.ueG S 84 f.a) (hq:q=1\/q=2) (sz:1000000000<=S.card):
 Nonempty p.zos:=by
 obtain ⟨U,szU,good⟩:=p.xbN hard hq (by omega)
 obtain ⟨V₀,sub₀,szV₀,same₀⟩:=p.uDKq hq U
 have qd:p.q0.natDegree<=_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
  (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
  (Nat.add_le_add j.ad f.hu)) p.gd))
 have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add udu.le qd)
 obtain ⟨V₁,sub₁,szV₁,B,m,bn,all⟩:=uDKo j pa _ (mul_ne_zero ndomN p.qn) V₀
  (fun z hz=>(good z (sub₀ hz)).mem) (by omega)
 obtain ⟨b,hb⟩:=Finset.card_pos.mp (show 0<V₁.card by omega)
 have bd:=(natDegree_le_of_dvd (show B∣j.h b from ⟨_,(all _ hb).1⟩)
  (j.hn b (good _ (sub₀ (sub₁ hb))).mem)).trans (good _ (sub₀ (sub₁ hb))).hw
 obtain ⟨V,sub₂,szV,cb⟩:=p.clean hq V₁ _ bn
 have sub':=sub₂.trans sub₁
 have keys:=fun z (hz:z∈V)=>all z (sub₂ hz)
 have sub:=sub'.trans sub₀
 have same:∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=
  fun _ hz _ hy=>same₀ _ (sub' hz) _ (sub' hy)
 have g: ∀ z∈V,p.Good z:=fun z hz=>good z (sub hz)
 have strips (z:K) (hz:z∈V) (y:K) (hy:y∈V):Nonempty (p.Strip z y):=
  ⟨B,m,bn,(keys z hz).1,(keys y hy).1,
   (g z hz).rem60 _ _ (keys z hz).1 (keys z hz).2,
   (g y hy).rem60 _ _ (keys y hy).1 (keys y hy).2,
   (p.Fko hard (g z hz) B _ (keys z hz).1 (keys z hz).2).2,
   (p.Fko hard (g y hy) B _ (keys y hy).1 (keys y hy).2).2,cb z hz,
   (g z hz).remDen _ _ (keys z hz).1 (keys z hz).2⟩
 by_cases flat: ∀z∈V,∀y∈V,p.d z y=0
 ·exact ⟨V,by omega,by omega,g,same,flat,strips⟩
 push Not at flat
 obtain ⟨y,hy,t,ht,n⟩:=flat
 obtain ⟨ey,cy⟩:=keys y hy
 obtain ⟨et,ct⟩:=keys t ht
 rw[p.xVa m ey et] at n
 have e:p.smwt m y t≠0:=mul_ne_zero (mul_ne_zero
  (pow_ne_zero _ (g _ hy).rn) (pow_ne_zero _ (g _ ht).rn)) (right_ne_zero_of_mul n)
 obtain ⟨W,sub',szW,cp⟩:=p.clean hq V _ e
 have:=p.smwtd m (g _ hy) (g _ ht) ey et cy ct
 refine ⟨W,by omega,by omega,fun z hz=>g z (sub' hz),
  fun z hz w hw=>same z (sub' hz) w (sub' hw),?_,fun z hz w hw=>strips z (sub' hz) w (sub' hw)⟩
 have ⟨_,_,rich,rt⟩:=hard
 have md (c:K) (hc:c∈S):(rich.M1 c).natDegree+(1048580-f.wmC)<=2*f.H.natDegree:=by
  obtain ⟨_,D,s,_,_,_,h,cap,_,_,m,_⟩:=rt c hc
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,uk0]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[m]
  have d1:=D.ulA 1
  have cc:=cap.2.1
  have co:=cap.1
  have sp:=f.zjs (D:=D) (by unfold weR;omega)
   cap.2.2.2.2.2.2.1 cap.2.1 cap.2.2.2.2.2.2.2
  unfold weR at sp
  unfold cost at cc co sp
  norm_num[Mi,ujX,wY] at d1 cc co sp ⊢
  omega
 have kept (z:K) (hz:z∈W):Nonempty (p.Kept z):=
  p.keep rich md z (g _ (sub' hz)) (p.xXc m rich md z y t (g _ (sub' hz)) (g _ hy) (g _ ht)
   (keys _ (sub' hz)).1 ey et (keys _ (sub' hz)).2 cy ct (cp _ hz))
 intro z hz w hw
 obtain ⟨a⟩:=kept z hz
 obtain ⟨b⟩:=kept w hw
 have eq:=same _ (sub' hz) _ (sub' hw)
 rcases le_total (j.h w).natDegree (j.h z).natDegree with le|le
 ·exact p.qkY hard a b eq le B (m z) (m w) (keys _ (sub' hz)).1 (keys _ (sub' hw)).1
   (keys _ (sub' hz)).2
 rw[d,mul_comm]
 exact p.qkY hard b a eq.symm le B (m w) (m z) (keys _ (sub' hw)).1 (keys _ (sub' hz)).1
  (keys _ (sub' hw)).2
end
section
open Twin
section
structure Reduced where
 t:K[X]
 V:K[X]
 tn:t≠0
 cop:IsCoprime t V
 gv:p.g*V=p.L*t
 tp:t^2*j.P=p.g*V^2
 at4:t^4∣j.A
theorem reduced:Nonempty p.Reduced:=by
 obtain ⟨u,t,V,un,cop,hg,hl⟩:=udK.split_pair (B:=p.L) (Or.inl p.gn)
 have tn:t≠0:=right_ne_zero_of_mul (hg ▸ p.gn:u*t≠0)
 have gv:p.g*V=p.L*t:=by rw[hg,hl];ring
 have tp:t^2*j.P=p.g*V^2:=by
  apply mul_left_cancel₀ p.gn
  rw[show p.g*(t^2*j.P)=p.g*j.P*t^2 by ring,p.lp,<-mul_pow,<-gv,mul_pow]
  ring
 refine ⟨t,V,tn,cop,gv,tp,?_⟩
 apply (show IsCoprime (t^4) (V^4) from cop.pow).dvd_of_dvd_mul_right
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 p.gn)).mp
 have h:=j.polar
 rw[p.e0,p.e1] at h
 refine ⟨-(p.r₁^4*j.C₀+p.r₀^4*j.C₁+f.H*p.r₀^2*p.r₁^2*j.P),?_⟩
 have e:=congrArg (fun x:K[X]=>x^2) tp
 change (t^2*j.P)^2=(p.g*V^2)^2 at e
 linear_combination t^4*h-j.A*e
theorem Vb2 {F:Type*} [Field F] {a b:F[X]} (x:b∣a) (y:b∣a.derivative):
 b∣core47 a:=EuclideanDomain.dvd_gcd x y
theorem qc3 {F:Type*} [Field F] (a:F[X]):core47 a∣a:=
 EuclideanDomain.gcd_dvd_left _ _
def pi (z:K):=core47 (f.a z)
theorem uAhF (wide:f.Wider) {z:K} (hz:p.Good z):
 (pi (f:=f) z).natDegree+f.weR<=112561/\
 2*(j.h z).natDegree+2*(p.r z).natDegree+3*(pi (f:=f) z).natDegree<=688606:=by
 have:=unP _ (f.an z hz.mem)
 have:=wide z hz.mem
 apply hz.fund53<;>unfold pi<;>omega
theorem xha (wide:f.Wider) {z:K} (hz:p.Good z):(pi (f:=f) z).natDegree<=112561:=by
 have:=(p.uAhF wide hz).1
 omega
theorem wrM (wide:f.Wider) {z:K} (hz:p.Good z):(pi (f:=f) z).natDegree+f.weR<=112561:=
 (p.uAhF wide hz).1
theorem uvx:f.H.natDegree+f.weR=2097152:=by
 have:=f.hu
 unfold weR
 omega
namespace Reduced
variable {p} (v:p.Reduced)
def u (z y:K):=(x q z+x q y)*v.V
theorem gu (z y:K):p.g*v.u z y=v.t*p.ofs z y:=by
 unfold u ofs
 rw[mul_left_comm,v.gv]
 ring
theorem td4 {z:K} (hz:p.Good z):4*v.t.natDegree<=(pi (f:=f) z).natDegree:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=qc3 _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (Vb2 a b) n
 rw[natDegree_pow] at d
 exact d
theorem td (wide:f.Wider) {z:K} (hz:p.Good z):v.t.natDegree<=28140:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=qc3 _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=(natDegree_le_of_dvd (Vb2 a b) n).trans
  (p.xha wide hz)
 rw[natDegree_pow] at d
 omega
theorem xO7 (z y:K):
 p.g^2*p.r y^4*j.Pz z+p.g^2*p.r z^4*j.Pz y+
  j.A*j.P^2*(x q z+x q y)^4+
  f.H*p.g^2*p.r z^2*p.r y^2*j.P*(x q z+x q y)^2=0:=by
 have h:=p.cr z
 have e:j.Pz y=j.Pz z+(x q z+x q y)^2*f.H*j.P+(x q z+x q y)^4*j.C₁:=by
  unfold Pz x zc47
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  linear_combination -(C (z^q)^2*f.H*j.P+C (z^q)^4*j.C₁)*CharTwo.two_eq_zero (R:=K[X])
 have d:p.r y=p.r z+(x q z+x q y)*p.r₁:=by
  unfold Pencil.r
  linear_combination -(x q z*p.r₁)*CharTwo.two_eq_zero (R:=K[X])
 rw[e,d,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,
  add_pow_char (p.r z) _ 2]
 linear_combination (x q z+x q y)^4*h+
  p.g^2*p.r z^4*(j.Pz z+f.H*j.P*(x q z+x q y)^2)*CharTwo.two_eq_zero (R:=K[X])
theorem pol (z y:K):
 p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
  j.A*(v.u z y)^4+f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 p.gn)
 have e:=congrArg (fun x:K[X]=>x^2) v.tp
 change (v.t^2*j.P)^2=(p.g*v.V^2)^2 at e
 unfold u
 linear_combination v.t^4*xO7 (p:=p) z y-j.A*(x q z+x q y)^4*e -
  f.H*p.g^2*p.r z^2*p.r y^2*v.t^2*(x q z+x q y)^2*v.tp
end Reduced
end
namespace Reduced
variable {p} (v:p.Reduced)
def eta (z y:K):=v.t*(p.r y*f.msg z+p.r z*f.msg y)+v.u z y
theorem eta2 (z y:K):f.H^2∣p.g*v.eta z y^2:=by
 have e:p.r y*f.msg z+p.r z*f.msg y=
  (x q z+x q y)*(p.r₁*f.Y0+p.r₀*f.Y1):=by
  unfold Pencil.r msg x
  linear_combination (p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
   CharTwo.two_eq_zero (R:=K[X])
 convert dvd_mul_of_dvd_right j.j2 (v.t^2*(x q z+x q y)^2) using 1
 rw[eta,e,add_pow_char _ _ 2,mul_pow,mul_pow,add_pow_char (p.r₁*f.Y0) _ 2,p.e0,p.e1,u]
 linear_combination -(x q z+x q y)^2*v.tp
theorem eta3 (z y:K):f.H^3∣j.A*v.eta z y^4:=by
 have u:=j.local_eq z
 have w:=j.local_eq y
 rw[p.r2] at u w
 have a:=dvd_add (dvd_mul_of_dvd_right u (p.r y^4*v.t^4))
  (dvd_mul_of_dvd_right w (p.r z^4*v.t^4))
 have b:=mul_dvd_mul_left f.H (v.eta2 z y)
 rw[<-pow_succ' _ 2] at b
 convert dvd_sub (dvd_add a (dvd_mul_of_dvd_right b (p.r z^2*p.r y^2*v.t^2)))
  (show f.H^3∣0 from dvd_zero _) using 1
 rw[sub_zero,eta,show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,mul_pow,
  add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2,mul_pow (v.t) _ 2,
  add_pow_char _ _ 2]
 linear_combination -v.pol z y+j.A*(v.u z y)^4*CharTwo.two_eq_zero (R:=K[X])-
  f.H*p.g*p.r z^2*p.r y^2*v.t^4*((p.r y*f.msg z)^2+(p.r z*f.msg y)^2)*
  CharTwo.two_eq_zero (R:=K[X])
end Reduced
end
section
def form (z:K) (P Q:K[X]):=
 j.A*P^4+f.H*p.g*(p.r z)^2*P^2*Q^2+j.Pz z*Q^4
def con (w:f.Rich) (z:K) (P Q:K[X]):=
 Q^6*w.M0 z+Q^4*w.M1 z*P^2+Q^2*w.M2 z*P^4+(j.h z*Q*P*p.form z P Q).derivative
theorem zmp (w:f.Rich) (z:K) (P Q l:K[X]):
 p.con w z (l*P) (l*Q)=l^6*p.con w z P Q:=by
 have e:(l^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
 rw[con,con,show p.form z (l*P) (l*Q)=l^4*p.form z P Q by unfold form;ring,
  show j.h z*(l*Q)*(l*P)*(l^4*p.form z P Q)=l^6*(j.h z*Q*P*p.form z P Q) by ring,
  derivative_mul (f:=l^6),e,zero_mul,zero_add]
 ring
theorem xhr (w:f.Rich) (z:K) (hz:z∈S) (P Q:K[X])
 (hit:f.H∣P+Q*f.msg z):f.H^4∣p.con w z P Q:=by
 let a:=Q*f.a z
 let b:=Q^3*(f.H*f.b z)
 let c:=Q^5*f.c z
 have e:a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c=
  Q^5*(f.c z+f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2):=by
  unfold a b c msg
  ring
 have f1:f.H^3∣a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c:=by
  rw[e];exact dvd_mul_of_dvd_right (f.fit z hz) _
 have mid:f.H∣b:=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 have small:f.H^2∣Q^4*w.M1 z+(b*(Q*f.msg z)).derivative:=by
  rw[show b*(Q*f.msg z)=Q^4*(f.H*f.b z*f.msg z) by unfold b;ring,derivative_mul,
   ufG,zero_mul,zero_add,<-mul_add]
  exact dvd_mul_of_dvd_right (w.m1 z hz) _
 have big:f.H^4∣Q^6*w.M0 z+Q^4*w.M1 z*(Q*f.msg z)^2+Q^2*w.M2 z*(Q*f.msg z)^4+
  ((a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)).derivative:=by
  have d:(Q^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
  rw[show (a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)=
   Q^6*((f.a z*(f.msg z)^4+f.H*f.b z*(f.msg z)^2+f.c z)*f.msg z)
   by unfold a b c;ring,derivative_mul (f:=Q^6),d,zero_mul,zero_add]
  convert dvd_mul_of_dvd_right (w.m0 z hz) (Q^6) using 1
  ring
 have h:=(lift47 (x:=f.H) (Yp:=P) (y:=Q*f.msg z) (a:=a) (b:=b) (c:=c) (p0:=Q^6*w.M0 z) (p1:=Q^4*w.M1 z) (p2:=Q^2*w.M2 z) (by rw[sub_eq_add_neg,CharTwo.neg_eq];exact hit)
  f1 mid small big).2.2
 rw[con,show j.h z*Q*P*p.form z P Q=(a*P^4+b*P^2+c)*P by
  unfold a b c form
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec z hz]
  ring]
 exact h
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
theorem zmA (z y:K) (P Q:K[X]):
 p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)=(p.r y)^4*v.t^4*p.form z P Q:=by
 unfold form
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
 linear_combination Q^4*v.pol z y-
  (p.r y)^4*v.t^4*j.Pz z*Q^4*CharTwo.two_eq_zero (R:=K[X])
end Reduced
end
section
def cG (w:f.Rich) (z y:K):=
 (j.h z)^2*(p.r z)^4*w.M1 y+p.xh z*p.xh y*(p.r y)^2*w.M1 z+
 (j.h z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
def qDL (w:f.Rich) (z y:K) (s:p.Strip z y):=
 (s.u z)^2*(p.r z)^4*w.M1 y+p.smxh s.u z*p.smxh s.u y*(p.r y)^2*w.M1 z+
 (s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
theorem Fme (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
 (flat:p.smd s.u z y=0):f.H^2∣p.qDL w z y s:=by
 let m:=(s.u z)^2*(p.r z)^4
 let n:=p.smxh s.u z*p.smxh s.u y*(p.r y)^2
 let u:=(s.u z)^2*(p.r z)^2*(p.r y)^2
 have mf:m.derivative=0:=by simp[m,derivative_mul,uc9,ufG]
 have nf:n.derivative=0:=by
  unfold n
  rw[derivative_mul,show (p.smxh s.u z*p.smxh s.u y).derivative=0 from flat,uc9]
  ring
 have uf:u.derivative=0:=by simp[u,derivative_mul,uc9]
 have v:=hsq (f:=f) _ (u*j.h y*p.r z) (p.qud z y)
 have e:f.H*(u*j.h y*p.r z)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
  m*(f.H*f.b y*f.msg y)+n*(f.H*f.b z*f.msg z)+u*(f.H*j.h y*p.r z*p.ofs z y):=by
  rw[p.br z hz.mem,p.br y hy.mem]
  rw[s.ez,s.ey]
  unfold m n u smxh
  ring
 rw[e,derivative_add,derivative_add,derivative_mul (f:=m),derivative_mul (f:=n),
  derivative_mul (f:=u),mf,nf,uf] at v
 simp only[zero_mul,zero_add] at v
 change f.H^2∣m*w.M1 y+n*w.M1 z+u*(f.H*j.h y*p.r z*p.ofs z y).derivative
 convert dvd_sub v (dvd_add (dvd_mul_of_dvd_right (w.m1 y hy.mem) m)
  (dvd_mul_of_dvd_right (w.m1 z hz.mem) n)) using 1
 linear_combination (m*w.M1 y+n*w.M1 z)*CharTwo.two_eq_zero (R:=K[X])
theorem Strip.flat {p:j.Pencil} {z y:K} (s:p.Strip z y) (flat:p.d z y=0):p.smd s.u z y=0:=by
 rw[p.xVa s.u s.ez s.ey] at flat
 exact (mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ s.bn)
theorem xG9 (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.qDL w z y s=0:=by
 by_contra n
 have d:=natDegree_le_of_dvd (p.Fme w z y s hz hy (s.flat flat)) n
 rw[natDegree_pow] at d
 have a:=s.rz
 have b:=s.ry
 have md:((s.u z)^2*(p.r z)^4*w.M1 y).natDegree<=3931774:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (w.md1 y hy.mem))).trans
  rw[natDegree_pow,natDegree_pow]
  omega
 have nd:(p.smxh s.u z*p.smxh s.u y*(p.r y)^2*w.M1 z).natDegree<=3931774:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le (p:=s.u z) (q:=p.r z)) (natDegree_mul_le (p:=s.u y) (q:=p.r y)))) (le_refl _)))
   (w.md1 z hz.mem))).trans
  rw[natDegree_pow]
  omega
 have gd:(f.H*j.h y*p.r z*p.ofs z y).natDegree<=3518734:=by
  have k:(f.H*j.h y*p.r z*p.ofs z y).natDegree<=_:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu (le_refl _)))
     (le_refl _))) (p.xmh z y))
  have:=p.Ld hy
  omega
 have ud:((s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative).natDegree<=3931774:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) ((natDegree_derivative_le _).trans
   (Nat.sub_le _ _)))).trans
  rw[natDegree_pow,natDegree_pow,natDegree_pow]
  omega
 have x:(p.qDL w z y s).natDegree<=3931774:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max md nd)) ud)
 have:=f.hd
 omega
theorem Fhw (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.cG w z y=0:=by
 have e:=p.xG9 w z y s hz hy same flat
 unfold cG xh
 rw[s.ez,s.ey]
 unfold qDL smxh at e
 rw[s.ey] at e
 linear_combination s.B^2*e
end
section
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
section
def pc (z y:K):=j.h y*p.r z*v.t*v.u z y
def cE (w:f.Rich) (z y:K):=
 p.xh z^2*v.t^2*w.M2 y+p.xh z*p.xh y*v.t^2*w.M2 z+
  j.h z^2*(v.pc z y*j.A).derivative
def cD (w:f.Rich) (z y:K):=v.t^4*p.r y^4*v.cE w z y
def cA (w:f.Rich) (z y:K):=
 j.h z^2*p.r z^6*v.t^6*w.M0 y+p.xh z*p.xh y*p.r y^4*v.t^6*w.M0 z+
 j.h z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 j.h z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 j.h z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
def nE (w:f.Rich) (z y:K) (s:p.Strip z y):=
 p.smxh s.u z^2*v.t^2*w.M2 y+p.smxh s.u z*p.smxh s.u y*v.t^2*w.M2 z+
  s.u z^2*(v.pc z y*j.A).derivative
def nD (w:f.Rich) (z y:K) (s:p.Strip z y):=v.t^4*p.r y^4*v.nE w z y s
def nA (w:f.Rich) (z y:K) (s:p.Strip z y):=
 s.u z^2*p.r z^6*v.t^6*w.M0 y+p.smxh s.u z*p.smxh s.u y*p.r y^4*v.t^6*w.M0 z+
 s.u z^2*p.r z^4*v.t^4*v.u z y^2*w.M1 y+
 s.u z^2*p.r z^2*v.t^2*v.u z y^4*w.M2 y+
 s.u z^2*p.r y^4*v.t^4*(v.pc z y*j.Pz z).derivative
theorem xga (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cA w z y=s.B^2*v.nA w z y s:=by
 unfold cA nA xh smxh
 rw[s.ez,s.ey]
 ring
theorem qCS (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cE w z y=s.B^2*v.nE w z y s:=by
 unfold cE nE xh smxh
 rw[s.ez,s.ey]
 ring
theorem Vui (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cD w z y=s.B^2*v.nD w z y s:=by
 rw[cD,nD,v.qCS w _ _ s,mul_left_comm]
theorem sixth (x:K[X]):(x^6).derivative=0:=by
 rw[show (6:ℕ)=3*2 from rfl,pow_mul,uc9]
theorem flatA (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
 (flat:p.d z y=0):(v.cA w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cA,derivative_add,derivative_mul,ukK,uc9,
  ufG,sixth,w.flat0 y hy.mem,w.flat0 z hz.mem,w.flat1 y hy.mem,
  w.flat2 y hy.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination p.r y^4*v.t^4*j.h z^2*(v.pc z y).derivative*(j.Pz z).derivative*CharTwo.two_eq_zero (R:=K[X])
theorem flatE (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
 (flat:p.d z y=0):(v.cE w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cE,derivative_add,derivative_mul,ukK,uc9,
  w.flat2 y hy.mem,w.flat2 z hz.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination j.h z^2*(v.pc z y).derivative*j.A.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem uBlI (z y:K) (flat:p.d z y=0) (P Q:K[X]):
 j.h z^2*(j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*
  p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)).derivative=
 p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative+
  j.h z^2*p.r y^4*v.t^4*Q^2*(v.pc z y*p.form z P Q).derivative:=by
 let m:=p.xh z*p.xh y*p.r y^4*v.t^6
 let n:=j.h z^2*p.r y^4*v.t^4*Q^2
 have mf:m.derivative=0:=by
  rw[show m=(p.xh z*p.xh y)*p.r y^4*v.t^6 from rfl,
   derivative_mul,derivative_mul,show (p.xh z*p.xh y).derivative=0 from flat,
   ufG,sixth]
  ring
 have nf:n.derivative=0:=by simp[n,derivative_mul,ufG,uc9]
 rw[v.zmA]
 let Z0:=j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*(p.r y^4*v.t^4*p.form z P Q)
 have e:j.h z^2*Z0=m*(j.h z*Q*P*p.form z P Q)+n*(v.pc z y*p.form z P Q):=by
  unfold Z0 m n pc xh
  ring
 have d:=congrArg derivative e
 rw[derivative_mul (f:=j.h z^2),uc9,derivative_add,derivative_mul (f:=m),
  derivative_mul (f:=n),mf,nf,zero_mul,zero_add,zero_mul,zero_add,zero_mul,zero_add] at d
 exact d
end
section
theorem jHO (z y:K) (P Q:K[X]):
 (v.pc z y*p.form z P Q).derivative=
  (v.pc z y*j.A).derivative*P^4+(p.r z)^2*P^2*Q^2*v.t^2*
  (f.H*j.h y*p.r z*p.ofs z y).derivative+(v.pc z y*j.Pz z).derivative*Q^4:=by
 have b:v.pc z y*(f.H*p.g*p.r z^2*P^2*Q^2)=
  (p.r z^2*P^2*Q^2*v.t^2)*(f.H*j.h y*p.r z*p.ofs z y):=by
  unfold pc
  linear_combination j.h y*p.r z^3*v.t*P^2*Q^2*f.H*v.gu z y
 have flat:(p.r z^2*P^2*Q^2*v.t^2).derivative=0:=by
  simp[derivative_mul,uc9]
 rw[form,mul_add,mul_add,b,<-mul_assoc (v.pc z y) j.A,
  <-mul_assoc (v.pc z y) (j.Pz z),derivative_add,derivative_add,
  derivative_mul (g:=P^4),derivative_mul (g:=Q^4),
  derivative_mul (f:=p.r z^2*P^2*Q^2*v.t^2),flat,ufG,ufG]
 ring
theorem pull (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) (P Q:K[X]):
 j.h z^2*p.con w y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)+
  p.xh z*p.xh y*p.r y^4*v.t^6*p.con w z P Q=
  v.cA w z y*Q^6+v.cD w z y*P^4*Q^2:=by
 have d:=v.uBlI z y flat P Q
 rw[v.jHO] at d
 have e:=p.Fhw w z y s hz hy same flat
 unfold cG at e
 unfold con cA cD cE
 rw[show p.xh z^2=(j.h z)^2*(p.r z)^2 by rw[xh,mul_pow]]
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow (p.r y*v.t*P) _ 2 2,
  add_pow_char (p.r y*v.t*P) _ 2]
 linear_combination d+v.t^6*p.r y^2*P^2*Q^4*e+
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative*
  CharTwo.two_eq_zero (R:=K[X])
theorem xJD (z y:K) (hz:p.Good z) {a:K[X]}
 (eq:pi (f:=f) z=a^2):f.H∣a*v.eta z y:=by
 have b:f.H^2∣f.a z*(v.eta z y^2)^2:=by
  rw[j.ea _ hz.mem,mul_assoc,<-pow_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:2<=3)).trans (v.eta3 z y)) _
 have c:=uBhu eq.symm b
 apply (f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow]
 exact c.trans (mul_dvd_mul (dvd_pow_self _ (by decide:2≠0)) dvd_rfl)
theorem qAr (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):
 f.H^4∣(pi (f:=f) z)^4*(v.nA w z y s+v.nD w z y s*(f.msg z)^4):=by
 obtain ⟨a,eq⟩:=(uiP _).mp (uAEU (f.a z))
 let P:=p.r y*v.t*f.msg z+v.u z y
 let Q:=p.r z*v.t
 have h:f.H∣a*P+(a*Q)*f.msg y:=by
  convert v.xJD z y hz eq using 1
  unfold P Q eta
  ring
 have h1:=p.xhr w y hy.mem (a*P) (a*Q) h
 rw[p.zmp] at h1
 have h2':f.H^4∣p.con w z (f.msg z) 1:=
  p.xhr w z hz.mem _ _ (by rw[one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _)
 have e:=v.pull w z y s hz hy same flat (f.msg z) 1
 simp only[one_pow,mul_one] at e
 rw[v.xga w _ _ s,v.Vui w _ _ s,mul_assoc (s.B^2),<-mul_add,
  xh,xh,s.ez,s.ey] at e
 have en:(s.u z)^2*p.con w y P Q+
  p.smxh s.u z*p.smxh s.u y*p.r y^4*v.t^6*p.con w z (f.msg z) 1=
  v.nA w z y s+v.nD w z y s*(f.msg z)^4:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 s.bn)
  unfold P Q smxh
  linear_combination e
 rw[<-en,mul_add]
 apply dvd_add
 ·rw[mul_left_comm]
  apply dvd_mul_of_dvd_right
  rw[pi,eq,<-pow_mul]
  exact h1.trans (mul_dvd_mul (pow_dvd_pow a (by decide:6<=2*4)) dvd_rfl)
 exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2' _) _
end
end Reduced
end
end Pencil
end LinearJet
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitLinScale60
end
section
section UnitGroupOfFourthLinearEquiv47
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
local notation "K" =>BinaryIRSProfile.Field
local notation "I" =>BinaryIRSProfile.Index
local notation "RatK" =>FractionRing BinaryIRSProfile.Field[X]
local notation (priority:=high) "X" =>Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 900000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
def uxH (z:K):=(j.A.natDegree+(j.h z).natDegree+f.weR+1-294000)/2
theorem u5R (z:K) (h:j.A.natDegree+(j.h z).natDegree+f.weR<=373008):
 j.uxH z<=39504/\j.A.natDegree+(j.h z).natDegree+f.weR<=294000+2*j.uxH z/\
 (j.uxH z=0\/2*j.uxH z+293999<=j.A.natDegree+(j.h z).natDegree+f.weR):=by
 unfold uxH
 omega
namespace Pencil
variable {j} (p:j.Pencil)
section
def hcap (z:K):=min (min 272718 (206520-2*(p.r z).natDegree)) ((8152559+72*f.weR)/100)
theorem cap1 (z:K):p.hcap z<=272718:=(min_le_left _ _).trans (min_le_left _ _)
theorem cap2 {z:K} (hz:p.Good z):p.hcap z+2*(p.r z).natDegree<=206520:=by
 have:=hz.rg
 unfold hcap
 omega
theorem cap3 (z:K):100*p.hcap z<=8152559+72*f.weR:=by unfold hcap;omega
theorem cap {z y:K} (s:p.Strip z y) (hz:p.Good z):
 (s.u z).natDegree<=p.hcap z/\(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
 have n:=j.hn z hz.mem
 rw[s.ez] at n
 have a:(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
  rw[s.ez,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hz.hw
 have:=hz.usJ
 have:=uvx (f:=f)
 have:=s.rz
 have:=s.nz
 unfold hcap
 omega
theorem xZP {z y:K} (s:p.Strip z y) (hy:p.Good y) (same:(p.r z).natDegree=(p.r y).natDegree):
 (s.u y).natDegree<=p.hcap z/\(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
 have n:=j.hn y hy.mem
 rw[s.ey] at n
 have a:(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
  rw[s.ey,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hy.hw
 have:=hy.usJ
 have:=uvx (f:=f)
 have:=s.ry
 have:=s.ny
 unfold hcap
 omega
theorem wze {z:K} (hz:p.Good z):
 j.A.natDegree+(j.h z).natDegree+f.weR<=373008:=by
 have e:=hz.aa51
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an,add_comm] at e
 omega
theorem xgZ (wide:f.Wider) {z:K} (hz:p.Good z):
 170954<=j.A.natDegree+(j.h z).natDegree:=by
 have d:=Twin.unP _ (f.an z hz.mem)
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
 have e:=wide z hz.mem
 rw[j.ea _ hz.mem] at e
 omega
theorem xeU {z:K} (hz:p.Good z):
 (j.Pz z).natDegree+(j.h z).natDegree+f.weR<=4567308:=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have:=hz.hw
  have:=uvx (f:=f)
  omega
 have e:=hz.cc51
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
  natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 omega
theorem XlD {z y:K} (hz:p.Good z) (hy:p.Good y):
 (j.Pz z).natDegree+(j.h z).natDegree+2*f.weR+(pi (f:=f) y).natDegree<=4618867:=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have hi:=hz.hw
  have lo:=uvx (f:=f)
  have pc:=Twin.unP _ (f.an y hy.mem)
  have aa:=hy.aa51
  unfold pi
  omega
 have e:=hy.cc70 z hz.mem
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
  natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 unfold pi;omega
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
theorem uAhg (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree):
 2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.weR+j.uxH z<=2*v.t.natDegree+2*(p.r z).natDegree+2218720/\
 ((pi (f:=f) z).natDegree+f.weR<=94000->
  2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.weR+j.uxH z<=
   2*v.t.natDegree+2*(p.r z).natDegree+2209720):=by
 have:=p.wrM wide hz
 have cl (y:K) (hy:p.Good y):(j.Pz y).natDegree+(j.h y).natDegree+f.weR<=4306861+(denominator (f.a z)).natDegree:=by
  by_cases n:j.Pz y=0
  ·rw[n,natDegree_zero]
   have:=hy.hw
   have:=uvx (f:=f)
   omega
  have e:=hz.cc75 y hy.mem
  rw[show f.c y=j.h y*j.Pz y from j.ec _ hy.mem,natDegree_mul (j.hn y hy.mem) n] at e
  omega
 have clz:=cl z hz
 have cly:=cl y hy
 have ceq:=Twin.unP _ (f.an z hz.mem)
 have cp:(pi (f:=f) z).natDegree+(denominator (f.a z)).natDegree=(j.h z).natDegree+j.A.natDegree:=by
  unfold pi
  rw[add_comm,ceq,j.ea _ hz.mem,natDegree_mul (j.hn _ hz.mem) j.an]
 have ps:=p.wrM wide hz
 have s66:=j.u5R z (p.wze hz)
 have π:(pi (f:=f) z).natDegree+170954<=j.A.natDegree+(j.h z).natDegree:=by
  have d:=Twin.unP _ (f.an z hz.mem)
  have b:=wide z hz.mem
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  rw[j.ea _ hz.mem] at b
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.uxH z<=
  121566+j.A.natDegree+(j.h z).natDegree/\
  ((pi (f:=f) z).natDegree+f.weR<=94000->
   (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.uxH z<=
    112562+j.A.natDegree+(j.h z).natDegree):=by
  have d:=Twin.unP _ (f.an z hz.mem)
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  have b:=wide z hz.mem
  have extra:=hz.bg75
  rw[j.ea _ hz.mem] at extra
  have r:=hz.bg53
  have cut72:=hz.bg72
  have sp:=j.u5R z (p.wze hz)
  have ps69:=p.wrM wide hz
  rw[j.ea _ hz.mem] at b r cut72
  unfold pi at ps69 ⊢
  rw[j.ea _ hz.mem] at ps69 ⊢
  constructor<;>omega
 by_cases n:v.u z y=0
 ·rw[n,natDegree_zero];constructor<;>omega
 have d:j.A*(v.u z y)^4=
  p.r y^4*v.t^4*j.Pz z+p.r z^4*v.t^4*j.Pz y+
  f.H*p.g*p.r z^2*p.r y^2*v.t^2*(v.u z y)^2:=by
  have e:=v.pol z y
  rw[add_right_comm] at e
  exact (eq_neg_of_add_eq_zero_right e).trans (CharTwo.neg_eq _)
 have a:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
  (p:=p.r y^4) (q:=v.t^4)) (le_refl (j.Pz z).natDegree))
 have b:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le
  (p:=p.r z^4) (q:=v.t^4)) (le_refl (j.Pz y).natDegree))
 have c:=natDegree_mul_le.trans (Nat.add_le_add
  (natDegree_mul_le.trans (Nat.add_le_add
   (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=p.g))
     (le_refl (p.r z^2).natDegree))) (le_refl (p.r y^2).natDegree)))
     (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^2).natDegree))
 have g:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)
 rw[<-d,natDegree_mul j.an (pow_ne_zero _ n)] at g
 simp only[natDegree_pow] at g
 have:=p.xgZ wide hz
 have:=p.xgZ wide hy
 have:=p.xeU hz
 have:=p.xeU hy
 have:=p.XlD hz hz
 have:=p.XlD hy hz
 have:=f.hu
 have:=hz.bg
 have:=uvx (f:=f)
 constructor<;>omega
end Reduced
end
section
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
theorem pcd (z y:K):(v.pc z y).natDegree<=(j.h y).natDegree+(p.r z).natDegree+
 v.t.natDegree+(v.u z y).natDegree:=
 natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le (le_refl _))) (le_refl _))
theorem Xm4 (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Strip z y):
 (v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.weR+2*j.uxH z<=5845298+p.hcap z+(s.u z).natDegree+
  6*(p.r z).natDegree+6*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^6)) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (p.r y^4).natDegree))) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^4)) (le_refl (v.t^4).natDegree))) (le_refl (v.u z y^2).natDegree))) (le_refl (w.M1 y).natDegree)))
 have d:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^2)) (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^4).natDegree))) (le_refl (w.M2 y).natDegree)))
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r y^4)) (le_refl (v.t^4).natDegree))) (natDegree_derivative_le (v.pc z y*j.Pz z))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)) d)) e))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.Pz z))
 have:=p.XlD hz hz
 obtain ⟨az,_,_⟩:=w.tight54 z hz.mem
 obtain ⟨ay,by1,cy⟩:=w.tight54 y hy.mem
 change (w.M0 z).natDegree+f.weR<=5615882 at az
 change (w.M0 y).natDegree+f.weR<=5615882 at ay
 change (w.M1 y).natDegree+f.weR<=3518732 at by1
 change (w.M2 y).natDegree+f.weR<=1421582 at cy
 have sc:(pi (f:=f) z).natDegree+f.weR+j.uxH z<=121566:=by
  have e:=Twin.unP _ (f.an z hz.mem)
  have s:=j.u5R z (p.wze hz)
  have d:=hz.aa71
  have q:=p.wrM wide hz
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi at q ⊢
  rw[j.ea _ hz.mem] at q ⊢
  omega
 have savedCore72:((pi (f:=f) z).natDegree+f.weR<=94000/\
  (pi (f:=f) z).natDegree+f.weR+j.uxH z<=106100)\/
  ((w.M0 z).natDegree+f.weR<=5584945/\(w.M0 y).natDegree+f.weR<=5584945/\
   (w.M1 y).natDegree+f.weR<=3487795/\(w.M2 y).natDegree+f.weR<=1390645):=by
  by_cases big:94000 < (pi (f:=f) z).natDegree+f.weR
  ·have ee:=Twin.unP _ (f.an z hz.mem)
   unfold pi weR at big
   have m:=w.lowCore72 z hz.mem (by clear*-big ee;omega)
   exact Or.inr ⟨(m z hz.mem).1,m y hy.mem⟩
  left
  refine ⟨le_of_not_gt big,?_⟩
  have e:=Twin.unP _ (f.an z hz.mem)
  have s:=j.u5R z (p.wze hz)
  have d:=hz.aa71
  have q:=le_of_not_gt big
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi at q ⊢
  rw[j.ea _ hz.mem] at q ⊢
  omega
 have pay:=v.uAhg wide hz hy same ord
 have:=p.wrM wide hz
 have:=p.cap s hz
 have:=p.xZP s hy same
 have:(p.smxh s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 have span:j.uxH z<=39504:=(j.u5R z (p.wze hz)).1
 simp only[natDegree_pow] at w0
 apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right w0 _) _) _).trans
 rcases savedCore72 with cut|save
 ·have good:=pay.2 cut.1
  omega
 omega
theorem degE (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Strip z y):
 2*(v.nE w z y s).natDegree+3*f.weR+(pi (f:=f) z).natDegree<=2937164+2*p.hcap z+2*(s.u z).natDegree+
  4*(p.r z).natDegree+4*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have saved69:=j.u5R z (p.wze hz)
 have:=p.wze hz
 have d0:(w.M2 z).natDegree+f.weR<=1421582:=(w.tight54 z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.weR<=1421582:=(w.tight54 y hy.mem).2.2
 have savedCore72:(pi (f:=f) z).natDegree+f.weR<=94000\/
  ((w.M2 z).natDegree+f.weR<=1390645/\(w.M2 y).natDegree+f.weR<=1390645):=by
  by_cases big:94000 < (pi (f:=f) z).natDegree+f.weR
  ·have ee:=Twin.unP _ (f.an z hz.mem)
   unfold pi weR at big
   have m:=w.lowCore72 z hz.mem (by clear*-big ee;omega)
   exact Or.inr ⟨(m z hz.mem).2.2,(m y hy.mem).2.2⟩
  exact Or.inl (le_of_not_gt big)
 have:=v.uAhg wide hz hy same ord
 have:=p.wrM wide hz
 have:=p.cap s hz
 have:=p.xZP s hy same
 have:(p.smxh s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 omega
theorem degD (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Strip z y):
 2*(v.nD w z y s).natDegree+3*f.weR+(pi (f:=f) z).natDegree<=2937164+2*p.hcap z+2*(s.u z).natDegree+
  12*(p.r z).natDegree+12*v.t.natDegree:=by
 have d:=v.degE w wide hz hy same ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 omega
theorem degE2 (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Strip z y):
 (v.nE w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.weR<=1616370+p.hcap z+(s.u z).natDegree+
  2*(p.r z).natDegree+2*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have saved69:=j.u5R z (p.wze hz)
 have:=p.wze hz
 have d0:(w.M2 z).natDegree+f.weR<=1421582:=(w.tight54 z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.weR<=1421582:=(w.tight54 y hy.mem).2.2
 have saveA72:(pi (f:=f) z).natDegree+f.weR<=99500\/
  j.A.natDegree+(j.h z).natDegree+f.weR<=316360:=by
  have e:=Twin.unP _ (f.an z hz.mem)
  have d:=hz.aa71
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at e d
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have savedCore72:(pi (f:=f) z).natDegree+f.weR<=94000\/
  ((w.M2 z).natDegree+f.weR<=1390645/\(w.M2 y).natDegree+f.weR<=1390645):=by
  by_cases big:94000 < (pi (f:=f) z).natDegree+f.weR
  ·have ee:=Twin.unP _ (f.an z hz.mem)
   unfold pi weR at big
   have m:=w.lowCore72 z hz.mem (by clear*-big ee;omega)
   exact Or.inr ⟨(m z hz.mem).2.2,(m y hy.mem).2.2⟩
  exact Or.inl (le_of_not_gt big)
 have:=v.uAhg wide hz hy same ord
 have:=p.wrM wide hz
 have:=p.cap s hz
 have:=p.xZP s hy same
 have:(p.smxh s.u z).natDegree<=(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree<=(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=uvx (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 omega
theorem degD2 (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Strip z y):
 (v.nD w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.weR<=1616370+p.hcap z+(s.u z).natDegree+
  6*(p.r z).natDegree+6*v.t.natDegree:=by
 have d:=v.degE2 w wide hz hy same ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 omega
end Reduced
end
section
def regular (z:K):=p.r z∣j.h z*(p.r z).derivative
theorem qQX (z y:K) (flat:p.d z y=0) (cop:IsCoprime (p.r z) (p.xh y)):
 p.regular z:=by
 have e:p.r z∣p.xh z:=dvd_mul_left _ _
 have g:p.r z∣(p.xh z).derivative:=by
  apply cop.dvd_of_dvd_mul_right
  rw[d,derivative_mul] at flat
  rw[(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
  exact dvd_mul_of_dvd_left e _
 rw[xh,derivative_mul] at g
 exact (dvd_add_right (dvd_mul_left _ _)).mp g
namespace Reduced
variable {p} (v:p.Reduced)
theorem xQf {z:K} (reg:p.regular z) (y:K) (s:p.Strip z y) (U:K[X]):
 p.r z∣s.u z^2*(v.pc z y*U).derivative:=by
 have reg:p.r z∣s.u z*(p.r z).derivative:=by
  unfold regular at reg
  rw[s.ez,mul_assoc] at reg
  exact s.cop.dvd_of_dvd_mul_left reg
 let V:=j.h y*v.t*v.u z y*U
 have e:v.pc z y*U=p.r z*V:=by unfold pc V;ring
 rw[e,derivative_mul,mul_add,sq,mul_assoc (s.u z),<-mul_assoc (s.u z) (p.r z).derivative]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left reg _) _)
  (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem jg8 (w:f.Rich) {z:K} (reg:p.regular z) (y:K) (s:p.Strip z y):
 p.r z∣v.nE w z y s:=by
 have e:p.r z∣p.smxh s.u z:=dvd_mul_left _ _
 exact dvd_add
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (e.trans (dvd_pow_self _ (by decide:2≠0))) _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _))
  (v.xQf reg y s _)
end Reduced
end
section
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
section
structure Ratio (w:f.Rich) (z y:K) where
 hz:p.Good z
 hy:p.Good y
 same:(p.r z).natDegree=(p.r y).natDegree
 ord:(j.h z).natDegree<=(j.h y).natDegree
 s:p.Strip z y
 c:K[X]
 d:K[X]
 c2:v.nA w z y s=c^2
 d2:v.nD w z y s=d^2
 hit:f.H^2∣pi (f:=f) z^2*(c+d*(f.msg z)^2)
 sd:(p.r y)^2∣d
theorem ratio (w:f.Rich) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Strip z y):
 Nonempty (v.Ratio w z y):=by
 have a:=v.flatA w z y hz hy flat
 have b:=v.flatE w z y hz hy flat
 rw[v.xga w _ _ s,derivative_mul,uc9,zero_mul,zero_add] at a
 rw[v.qCS w _ _ s,derivative_mul,uc9,zero_mul,zero_add] at b
 obtain ⟨c,ce⟩:=(uiP _).mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ s.bn))
 obtain ⟨e,ee⟩:=(uiP _).mp ((mul_eq_zero.mp b).resolve_left (pow_ne_zero _ s.bn))
 let d:=p.r y^2*(v.t^2*e)
 have de:v.nD w z y s=d^2:=by rw[nD,ee];unfold d;ring
 refine ⟨hz,hy,same,ord,s,c,d,ce,de,?_,dvd_mul_right _ _⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:=v.qAr w z y s hz hy same flat
 rw[ce,de,show (f.msg z)^4=((f.msg z)^2)^2 by ring,
  <-mul_pow,<-add_pow_char c (d*(f.msg z)^2) 2] at h
 rw[<-pow_mul,mul_pow,<-pow_mul]
 exact h
namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a:v.Ratio w z y)
theorem dc (wide:f.Wider):
 2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.weR+2*j.uxH z<=5845298+p.hcap z+(a.s.u z).natDegree+
  6*(p.r z).natDegree+6*v.t.natDegree:=by
 have b:=v.Xm4 w wide a.hz a.hy a.same a.ord a.s
 rw[a.c2,natDegree_pow] at b
 exact b
theorem dd (wide:f.Wider):
 4*a.d.natDegree+3*f.weR+(pi (f:=f) z).natDegree<=2937164+2*p.hcap z+2*(a.s.u z).natDegree+
  12*(p.r z).natDegree+12*v.t.natDegree:=by
 have b:=v.degD w wide a.hz a.hy a.same a.ord a.s
 rw[a.d2,natDegree_pow] at b
 omega
theorem dsmall (wide:f.Wider):a.d.natDegree<=1170000:=by
 have:=a.dd wide
 have:=p.cap a.s a.hz
 have:=p.cap2 a.hz
 have:=p.cap1 z
 have:=a.hz.hw
 have:=a.hz.rg
 have:=v.td wide a.hz
 omega
theorem dn (en:v.cE w z y≠0):a.d≠0:=by
 have en:v.nE w z y a.s≠0:=by
  intro h
  apply en
  rw[v.qCS w _ _ a.s,h,mul_zero]
 intro n
 exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 v.tn) (pow_ne_zero 4 a.hy.rn)) en
  (by rw[show v.t^4*p.r y^4*v.nE w z y a.s=v.nD w z y a.s from rfl,a.d2,n,zero_pow (by decide:2≠0)])
theorem xmP {x:K} (b:v.Ratio w z x):
 f.H^2∣pi (f:=f) z^2*(a.c*b.d+b.c*a.d):=by
 convert dvd_sub (dvd_mul_of_dvd_left a.hit b.d) (dvd_mul_of_dvd_left b.hit a.d) using 1
 linear_combination pi (f:=f) z^2*b.c*a.d*CharTwo.two_eq_zero (R:=K[X])
end Ratio
end
namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a:v.Ratio w z y)
section
private theorem u99 {s u:K[X]} (dvd:f.H^2∣s^11*u):
 f.H^2∣s^2*u:=by
 obtain ⟨g,d,t,_,cp,eH,es⟩:=udK.split_pair (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have cop:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact cop.mul_right cp
 have d0:d^2∣s^11*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 2).trans dvd
 have du:d^2∣u:=(show IsCoprime (d^2) (s^11) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd gs 2) du
private theorem Vqx {P t R V:K[X]} (square: ∃s:K[X],P=s^2)
 (cut:t^4∣P) (cop:IsCoprime R f.H) (hit:f.H^2∣P^2*V) (paid:R*t^3∣V):
 f.H^2*R*t^5∣P*V:=by
 obtain ⟨s,e⟩:=square
 obtain ⟨m,hm⟩:t^2∣s:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact cut
 obtain ⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^2∣(t*m)^11*Q:=by
  apply (show IsCoprime (f.H^2) R from cop.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at hit
  convert dvd_mul_of_dvd_left hit (m^7) using 1
  ring
 obtain ⟨u,hu⟩:=u99 h
 refine ⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^5*((t*m)^2*Q):=by ring
  _=_:=by rw[hu];ring
private theorem cA49 {x:K} (b:v.Ratio w z x) (reg:p.regular z):
 p.r z*v.t^2∣b.c^2:=by
 rw[<-b.c2,nA]
 have e:p.r z∣p.smxh b.s.u z:=dvd_mul_left _ _
 have d (k:ℕ) (h:k≠0):p.r z∣b.s.u z^2*p.r z^k:=
  dvd_mul_of_dvd_right (dvd_pow_self _ h) _
 apply dvd_add
 ·apply dvd_add
  ·apply dvd_add
   ·apply dvd_add
    ·exact dvd_mul_of_dvd_left (mul_dvd_mul (d 6 (by decide)) (pow_dvd_pow _ (by decide:2<=6))) _
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
     (pow_dvd_pow _ (by decide:2<=6))) _
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 4 (by decide))
    (pow_dvd_pow _ (by decide:2<=4))) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 2 (by decide)) dvd_rfl) _) _
 rw[show b.s.u z^2*p.r x^4*v.t^4*(v.pc z x*j.Pz z).derivative=
  (b.s.u z^2*(v.pc z x*j.Pz z).derivative*p.r x^4)*v.t^4 by ring]
 exact mul_dvd_mul (dvd_mul_of_dvd_left (v.xQf reg x b.s _) _) (pow_dvd_pow _ (by decide:2<=4))
private theorem uAlj {x:K} (b:v.Ratio w z x) (reg:p.regular z):
 p.r z*v.t^3∣a.c*b.d:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:p.r z*v.t^4∣b.d^2:=by
  rw[<-b.d2,nD,mul_comm (v.t^4*p.r x^4)]
  exact mul_dvd_mul (v.jg8 w reg x b.s) (dvd_mul_right _ _)
 rw[mul_pow a.c,show (p.r z*v.t^3)^2=(p.r z*v.t^2)*(p.r z*v.t^4) by ring]
 exact mul_dvd_mul (cA49 a reg) h
theorem cross {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z):
 a.c*b.d=b.c*a.d:=by
 let V:=a.c*b.d+b.c*a.d
 have cut:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply Vb2 d
  obtain ⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have d0:f.H^2*p.r z*v.t^5∣pi (f:=f) z*V:=
  Vqx ((uiP _).mp (uAEU (f.a z))) cut a.hz.cop (a.xmP b)
   (dvd_add (a.uAlj b reg) (b.uAlj a reg))
 have vn:V=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd d0 (mul_ne_zero
   (uASs (f.an _ a.hz.mem)) n)
  rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) a.hz.rn) (pow_ne_zero _ v.tn),
   natDegree_mul (pow_ne_zero _ f.hn) a.hz.rn,natDegree_pow,natDegree_pow] at d
  have b0:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_add_le _ _).trans
   (max_le_max natDegree_mul_le natDegree_mul_le))))
  have:=a.dc wide
  have:=a.dd wide
  have:=b.dc wide
  have:=b.dd wide
  have:=p.cap b.s b.hz
  have:=p.cap a.s a.hz
  have:=p.cap1 z
  have:=p.cap2 a.hz
  have:=v.td wide a.hz
  have:=p.wrM wide a.hz
  have:=v.td4 a.hz
  have:=uvx (f:=f)
  have:=f.hd
  omega
 exact (eq_neg_of_add_eq_zero_left vn).trans (CharTwo.neg_eq _)
theorem c_dvd {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z)
 (cop:IsCoprime (p.r y) b.d):(p.r y)^2∣a.c:=by
 apply cop.pow_left.dvd_of_dvd_mul_right
 rw[a.cross b wide reg]
 exact dvd_mul_of_dvd_right a.sd _
set_option maxHeartbeats 1950000 in
theorem juM (wide:f.Wider):
 (a.c*a.d).derivative=0:=by
 have deriv {A:K[X]} (d:f.H^2∣A):f.H^2∣A.derivative:=by
  obtain ⟨B,h⟩:=d
  rw[h,derivative_mul,uc9,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have h:=deriv
  (dvd_mul_of_dvd_left a.hit a.d)
 rw[show pi (f:=f) z^2*(a.c+a.d*f.msg z^2)*a.d=
  pi (f:=f) z^2*(a.c*a.d+(a.d*f.msg z)^2) by ring,
  derivative_mul,uc9,derivative_add,uc9,
  zero_mul,zero_add,add_zero] at h
 obtain ⟨e,eq⟩:=a.sd
 have de:a.c*a.d=p.r y^2*(a.c*e):=by rw[eq];ring
 rw[de,derivative_mul,uc9,zero_mul,zero_add,mul_left_comm] at h
 rw[de,derivative_mul,uc9,zero_mul,zero_add]
 have h1:=(a.hy.cop.symm.pow).dvd_of_dvd_mul_left h
 have h2:f.H^2∣pi (f:=f) z*(a.c*e).derivative:=by
  obtain ⟨s,hs⟩:=(uiP _).mp (uAEU (f.a z))
  unfold pi at h1 ⊢
  rw[hs] at h1 ⊢
  apply u99
  convert dvd_mul_of_dvd_left h1 (s^7) using 1
  ring
 by_cases n:e=0
 ·rw[n,mul_zero,map_zero,mul_zero]
 have de0:=v.degD2 w wide a.hz a.hy a.same a.ord a.s
 rw[a.d2,natDegree_pow] at de0
 rw[eq,natDegree_mul (pow_ne_zero _ a.hy.rn) n,natDegree_pow,<-a.same] at de0
 suffices (a.c*e).derivative=0 by rw[this,mul_zero]
 by_contra bad
 have d:=natDegree_le_of_dvd h2 (mul_ne_zero (uASs (f.an _ a.hz.mem)) bad)
 rw[natDegree_pow] at d
 have qx:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_derivative_le _).trans
  ((Nat.sub_le _ _).trans natDegree_mul_le))))
 have:=a.dc wide
 have:=p.cap a.s a.hz
 have:=p.cap2 a.hz
 have:=v.td wide a.hz
 have:=p.wrM wide a.hz
 have:=uvx (f:=f)
 have:=f.hd
 have:=(p.uAhF wide a.hz).2
 have:=a.hz.wij.2
 have:=a.s.dz
 have:=a.s.rz
 have:=(j.u5R z (p.wze a.hz)).2.1
 have ac:(f.a z).natDegree=j.A.natDegree+(j.h z).natDegree:=by
  rw[j.ea z a.hz.mem,natDegree_mul (j.hn z a.hz.mem) j.an,add_comm]
 have:=v.td4 a.hz
 have:=unP _ (f.an z a.hz.mem)
 have:=wide z a.hz.mem
 unfold pi at *
 omega
end
section
def norm:=j.A*a.c^2+f.H*j.B z*(a.c*a.d)+j.Pz z*a.d^2
theorem jB4 (wide:f.Wider) (n:a.d≠0):a.norm≠0:=by
 intro h
 obtain ⟨B,e⟩:=(uiP _).mp (a.juM wide)
 apply f.noRoot z a.hz.mem B a.d n
 rw[j.ea _ a.hz.mem,show f.b z=j.h z*j.B z from j.eb z a.hz.mem,
  show f.c z=j.h z*j.Pz z from j.ec z a.hz.mem,
  show B^4=(B^2)^2 by ring,<-e]
 unfold norm at h
 linear_combination j.h z*a.d^2*h
theorem FUQ:f.H^3∣pi (f:=f) z^3*a.norm:=by
 have high:f.H^4∣pi (f:=f) z^4*(a.c^2+a.d^2*f.msg z^4):=by
  have d:=pow_dvd_pow_of_dvd a.hit 2
  rw[<-pow_mul,mul_pow,<-pow_mul,add_pow_char _ _ 2,mul_pow,<-pow_mul] at d
  exact d
 have lower:f.H^3∣pi (f:=f) z^3*(a.c^2+a.d^2*f.msg z^4):=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[<-pow_mul,mul_pow,<-pow_mul,show (3:ℕ)*4=4*3 from rfl,pow_mul,pow_mul]
  exact (pow_dvd_pow_of_dvd high 3).trans
   (by rw[mul_pow];exact mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:3<=4)))
 have mid:=mul_dvd_mul_left f.H a.hit
 rw[<-pow_succ' _ 2] at mid
 have base:=j.local_eq z
 convert dvd_sub (dvd_add (dvd_mul_of_dvd_left lower j.A)
  (dvd_mul_of_dvd_left mid (pi (f:=f) z*j.B z*a.d)))
   (dvd_mul_of_dvd_left base (pi (f:=f) z^3*a.d^2)) using 1
 unfold norm
 linear_combination pi (f:=f) z^3*j.Pz z*a.d^2*CharTwo.two_eq_zero (R:=K[X])
theorem Fio (c:(p.r y)^2∣a.c):(p.r y)^4∣a.norm:=by
 have d:=a.sd
 have cd:=mul_dvd_mul c d
 have cc:=mul_dvd_mul c c
 have dd:=mul_dvd_mul d d
 rw[<-pow_add] at cd cc dd
 unfold norm
 rw[sq a.c,sq a.d]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right cc _) (dvd_mul_of_dvd_right cd _))
  (dvd_mul_of_dvd_right dd _)
end
section
theorem uCbk (wide:f.Wider):
 a.norm.natDegree+2*(pi (f:=f) z).natDegree+3*f.weR<=6291455+5*(p.r z).natDegree+6*v.t.natDegree:=by
 have b:4*((j.B z).natDegree+(j.h z).natDegree)+3*(pi (f:=f) z).natDegree+f.weR<=
  1550000+4*j.uxH z:=by
  have bg:=a.hz.bg72
  have sa:=a.hz.aa71
  have sb:=a.hz.spanB
  have span:=f.zjA.2.1
  have sf:=a.hz.bg53
  have sg:=a.hz.bg75
  have ps:=p.wrM wide a.hz
  have eq:=Twin.unP _ (f.an z a.hz.mem)
  have up:=(j.u5R z (p.wze a.hz)).2.1
  have mul:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by
   rw[j.ea z a.hz.mem,natDegree_mul (j.hn z a.hz.mem) j.an]
  unfold pi at ps ⊢
  rw[p.r2]
  have d:=natDegree_mul_le (p:=p.g) (q:=(p.r z)^2)
  rw[natDegree_pow] at d
  omega
 have ⟨us,hs⟩:=p.cap a.s a.hz
 have capr:=p.cap2 a.hz
 have capl:=p.cap3 z
 have sc:=(j.u5R z (p.wze a.hz)).2.1
 have cc:=p.XlD a.hz a.hz
 have dc:=a.dc wide
 have dd:=a.dd wide
 have tot:=uvx (f:=f)
 have l:=natDegree_mul_le (p:=j.A) (q:=a.c^2)
 have m:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=j.B z))
  (natDegree_mul_le (p:=a.c) (q:=a.d)))
 have u:=natDegree_mul_le (p:=j.Pz z) (q:=a.d^2)
 rw[natDegree_pow] at l u
 have ps:=p.wrM wide a.hz
 have room:2*(p.hcap z+(p.r z).natDegree)<=288046+f.weR:=by clear * - capr capl;omega
 have cover:p.hcap z+(a.s.u z).natDegree+(p.r z).natDegree<=
  144023+(j.h z).natDegree+f.weR/2:=by clear * - room hs;omega
 unfold norm
 have cap:=(natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max l m)) u)
 apply (Nat.add_le_add_right (Nat.add_le_add_right cap _) _).trans
 simp only [<- max_add_add_right]
 apply max_le
 ·apply max_le
  ·clear*-sc dc cover
   omega
  ·clear*-b dc dd cover ps tot
   omega
 ·clear*-cc dd cover ps
  omega
private theorem uCbj {s u:K[X]} (dvd:f.H^3∣s^14*u):
 f.H^3∣s^4*u:=by
 obtain ⟨g,d,t,_,cp,eH,es⟩:=udK.split_pair (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have cop:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact cop.mul_right cp
 have d0:d^3∣s^14*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 3).trans dvd
 have du:d^3∣u:=(show IsCoprime (d^3) (s^14) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul ((pow_dvd_pow_of_dvd gs 3).trans (pow_dvd_pow _ (by decide:3<=4))) du
private theorem uCbm {P t R V:K[X]} (square: ∃s:K[X],P=s^2)
 (cut:t^4∣P) (cop:IsCoprime R f.H) (hit:f.H^3∣P^3*V) (paid:R*t^2∣V):
 f.H^3*R*t^6∣P^2*V:=by
 obtain ⟨s,e⟩:=square
 obtain ⟨m,hm⟩:t^2∣s:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[<-pow_mul,<-e];exact cut
 obtain ⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^3∣(t*m)^14*Q:=by
  apply (show IsCoprime (f.H^3) (R) from cop.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at hit
  convert dvd_mul_of_dvd_left hit (m^8) using 1
  ring
 obtain ⟨u,hu⟩:=uCbj h
 refine ⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^6*((t*m)^4*Q):=by ring
  _=_:=by rw[hu];ring
private theorem uC8O:v.t^2∣a.d:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[<-pow_mul,<-a.d2,nD]
 exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
private theorem uC8S (reg:p.regular z):p.r z*v.t^2∣a.norm:=by
 have cd:p.r z*v.t^2∣a.c*a.d:=
  (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=3))).trans (a.uAlj a reg)
 have dd:p.r z*v.t^4∣a.d^2:=by
  rw[<-a.d2,nD,mul_comm (v.t^4*p.r y^4)]
  exact mul_dvd_mul (v.jg8 w reg y a.s) (dvd_mul_right _ _)
 unfold norm
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right (cA49 a reg) _) (dvd_mul_of_dvd_right cd _))
  (dvd_mul_of_dvd_right ((mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2<=4))).trans dd) _)
include a in
theorem jvW {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z)
 (cop:IsCoprime (p.r y) b.d) (en:v.cE w z y≠0):False:=by
 have cut:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply Vb2 d
  obtain ⟨q0,eq⟩:=d
  rw[eq,derivative_mul,ufG,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have ct:IsCoprime (p.r y) (v.t^2):=cop.of_isCoprime_of_dvd_right b.uC8O
 have rz:p.r z∣b.d^2:=by
  rw[<-b.d2,nD]
  exact dvd_mul_of_dvd_right (v.jg8 w reg x b.s) _
 have cz:IsCoprime (p.r y) (p.r z):=
  (show IsCoprime (p.r y) (b.d^2) from cop.pow_right).of_isCoprime_of_dvd_right rz
 have div:f.H^3*((p.r y)^4*p.r z)*v.t^6∣pi (f:=f) z^2*a.norm:=by
  apply uCbm ((uiP _).mp (uAEU (f.a z))) cut
   (a.hy.cop.pow_left.mul_left a.hz.cop) a.FUQ
  rw[mul_assoc]
  exact (cz.mul_right ct).pow_left.mul_dvd (a.Fio (a.c_dvd b wide reg cop)) (a.uC8S reg)
 have n:=mul_ne_zero (pow_ne_zero 2 (uASs (f.an z a.hz.mem)))
  (a.jB4 wide (a.dn en))
 have k:=natDegree_le_of_dvd div n
 have pn:=mul_ne_zero (pow_ne_zero 4 a.hy.rn) a.hz.rn
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) pn) (pow_ne_zero _ v.tn),
  natDegree_pow (p:=v.t),natDegree_mul (pow_ne_zero _ f.hn) pn,
  natDegree_mul (pow_ne_zero _ a.hy.rn) a.hz.rn,natDegree_pow,natDegree_pow,<-a.same] at k
 have m:=k.trans natDegree_mul_le
 have:=v.td4 a.hz
 have:=a.uCbk wide
 rw[natDegree_pow] at m
 have:=uvx (f:=f)
 have:=a.hz.rg
 have:=p.wrM wide a.hz
 have:=v.td wide a.hz
 have:=p.cap2 a.hz
 have:=f.hd
 omega
end
end Ratio
section
theorem azero (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
 (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0)
 (ord:(j.h z).natDegree<=(j.h y).natDegree) (s:p.Strip z y) (e:v.cE w z y=0):v.cA w z y=0:=by
 have div:=v.qAr w z y s hz hy same flat
 rw[v.qCS w _ _ s] at e
 have ne:=(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ s.bn)
 rw[v.xga w _ _ s]
 apply mul_eq_zero_of_right
 rw[nD,ne,mul_zero,zero_mul,add_zero] at div
 by_contra n
 have nn:=mul_ne_zero (pow_ne_zero 4 (uASs (f.an z hz.mem))) n
 have d:=(natDegree_le_of_dvd div nn).trans natDegree_mul_le
 have:=v.Xm4 w wide hz hy same ord s
 have:=p.cap s hz
 rw[natDegree_pow,natDegree_pow] at d
 have:=p.cap1 z
 have:=hz.hw
 have:=hz.rg
 have:=v.td wide hz
 have:=p.wrM wide hz
 have:=uvx (f:=f)
 have:=f.hd
 omega
structure Equiv (w:f.Rich) where
 z:K
 V:Finset K
 size:48000000<=V.card
 loss:S.card<=V.card+510000000
 hz:p.Good z
 reg:p.regular z
 good: ∀y∈V,p.Good y
 same: ∀y∈V,(p.r z).natDegree=(p.r y).natDegree
 flat: ∀y∈V,p.d z y=0
 strip:∀y∈V,Nonempty (p.Strip z y)
 ce: ∀y∈V,v.cE w z y=0
 ca: ∀y∈V,v.cA w z y=0
namespace Equiv
variable {v} {w:f.Rich} (u:v.Equiv w)
theorem pull (y:K) (hy:y∈u.V) (P Q:K[X]):
 j.h u.z^2*p.con w y (p.r y*v.t*P+v.u u.z y*Q) (p.r u.z*v.t*Q)=
  p.xh u.z*p.xh y*p.r y^4*v.t^6*p.con w u.z P Q:=by
 obtain ⟨s⟩:=u.strip y hy
 have e:=v.pull w u.z y s u.hz (u.good y hy) (u.same y hy) (u.flat y hy) P Q
 rw[u.ca y hy,cD,u.ce y hy,mul_zero,zero_mul,zero_mul,zero_mul,add_zero] at e
 exact (eq_neg_of_add_eq_zero_left e).trans (CharTwo.neg_eq _)
end Equiv
end
end Reduced
end
end Pencil
end LinearJet
end
end ubr
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2
end
end UnitGroupOfFourthLinearEquiv47
end
