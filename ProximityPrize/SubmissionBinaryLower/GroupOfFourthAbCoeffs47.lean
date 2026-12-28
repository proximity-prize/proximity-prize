import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
set_option linter.all false
set_option Elab.async false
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Twin
variable {S:ubh D} (f:Twin S)
section
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
noncomputable def ueZ (D:ubN):=Finset.univ.filter fun j=> 3≤ D.k j
theorem urk:(loc (ueZ D)).natDegree=D.n3:=by
 unfold ueZ ubN.n3
 exact loc_deg (Finset.univ.filter fun j:I=> 3≤ D.k j)
omit [CharP F 2] in
theorem ukH (h:0< v4 i x (loc (ueZ D))):
  v4 i x Ndom=1∧v4 i x (loc (ueZ D))=1:=by
 have dvd:loc (ueZ D)∣Ndom:=by
  rw[uAXz]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=vdvd i x ndomN dvd
 have:=vnode i x
 omega
theorem uCci (y:K):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (ueL S)^4*f.E:=by
 rw[←f.oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(f.Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,←f.dd]
      linear_combination Ndom*D.gj 1*(C y)^2*f.Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,ukk _ _ _ _ (ufG _) (uku _),
   op_aM _ _ _ f.mh,mul_zero,add_zero]
include f in
theorem uD0e (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3≤ D.k j):
  At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (ueL S))) ∧
  At4 i x (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0) 5 ∧
  3≤ v4 i x (D.gj 1)∧1≤ v4 i x (D.gj 2):=by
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
 refine ⟨?_,div 5 _ ((pow_dvd_pow _ (by omega:5≤2*D.k j-1)).trans (recv47 D j)),
   div 3 _ ((pow_dvd_pow _ (by omega:3≤2*D.k j-3)).trans
    (ujA.ul2 (D:=D) j)) bn,
   div 1 _ ((pow_dvd_pow _ (by omega:1≤2*D.k j-5)).trans (D.utB j)) D.ucc⟩
 intro nz
 by_cases hg:0< v4 i x (loc (ueL S))
 case neg=> have:=vnn i x (S.R+delta S*C (D.y j));omega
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
  1≤ v4 i x (D.gj 2)∧3≤ v4 i x (D.gj 1) ∧
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (ueL S)))
   (5+2*v4 i x (delta S))≤4*v4 i x (loc (ueL S))+v4 i x f.E:=by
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
theorem uAkg (p:Cool f) (h:0< v4 i x (loc (ueZ D))):
  3+v4 i x (loc (off S))≤ v4 i x f.E ∧
  (v4 i x f.E=3→v4 i x (delta S)≤4∧3≤ v4 i x p.n):=by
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
variable {F:Type*} [Field F] [CharP F 2] (i:K →+* F) (x:F)
omit [CharP F 2] in
theorem uAiL (h:0< v4 i x (loc (ueZ D))):v4 i x (loc (low D))=0:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 have:=vnn i x (loc (low D))
 by_contra! ne
 obtain ⟨w,hw,hwx⟩:=vloc i x (show 0< v4 i x (loc (low D)) by omega)
 have eq:w=j:=BinaryIRSProfile.domain.injective (i.injective (hwx.symm.trans hx))
 subst w
 exact (not_lt.mpr (le_trans (by decide:(2:ℕ)≤3) (Finset.mem_filter.mp hj).2))
  (Finset.mem_filter.mp hw).2
include f in
theorem uAm6 (h:0< v4 i x (loc (ueZ D))):
  v4 i x f.Δ+1≤v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 have hk:3≤D.k j:=(Finset.mem_filter.mp hj).2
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
  have ar:=((a4 i x (D.gj 2)).mul m1).weaken (show (3:ℤ)≤_ by omega)
  have br:=((a4 i x (D.gj 1)).mul (a40 i x (Mi D 2))).weaken (show (3:ℤ)≤_ by omega)
  have v:= (a4 i x (delta S)).mul (ar.add br)
  rw[←eq] at v
  have w:=v (mul_ne_zero (pow_ne_zero _ f.qn) rn)
  rw[vmul i x (pow_ne_zero _ f.qn) rn,vpow i x f.qn] at w
  have:=f.vΔ i x
  norm_num at w
  omega
 have qq:=congrArg (v4 i x) f.q2
 rw[vpow i x f.qn] at qq
 have n:(D.gj 2*D.gj 1).derivative≠0:=by rw[←f.q2];exact pow_ne_zero _ f.qn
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:ubN}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
namespace ubr
open Matrix
variable {S:Finset K} {q:ℕ} (f:ubr S q)
noncomputable section
namespace udK
variable {f} {s:f.udK}
theorem uBi8 (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4 → K[X])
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
 (rows:∀i,∃z∈S,M i=f.row z∧d∣f.a z∧B∣f.b z∧T∣f.a z∧T^2∣f.b z):
 s.D*d*(B*T^2)∣M.det:=by
 choose z hz e using rows
 have d0 (i:Fin 4):d∣M i 0:=by rw[(e i).1];exact (e i).2.1
 have d1 (i:Fin 4):d∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.1 (C ((z i)^q)^4)
 have a0 (i:Fin 4):T∣M i 0:=by rw[(e i).1];exact (e i).2.2.2.1
 have a1 (i:Fin 4):T∣M i 1:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.1 (C ((z i)^q)^4)
 have b2 (i:Fin 4):B∣M i 2:=by rw[(e i).1];exact (e i).2.2.1
 have b3 (i:Fin 4):B∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.1 (C ((z i)^q)^2)
 have t3 (i:Fin 4):T^2∣M i 3:=by rw[(e i).1];exact dvd_mul_of_dvd_right (e i).2.2.2.2 (C ((z i)^q)^2)
 have mb:B*T^2∣M.det:=by rw[mul_comm];exact det_both M T B a0 a1 b2 b3
 obtain ⟨E,me⟩:=mb
 by_cases n:B*T^2=0
 ·simp[me,n]
 choose k sol using fun i=>show s.D∣M i ⬝ᵥ s.localV by rw[(e i).1];exact s.local_dvd _ (hz i)
 have div (j:Fin 4):s.D*(if j.val<2 then d else 1)∣E*s.localV j:=by
  obtain ⟨x,xe⟩:=uBi8 M k d B T d0 d1 a0 a1 b2 b3 t3 j
  have eq:=u1r M k s.localV s.D sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ n
  linear_combination eq
 have v:s.D*d∣E:=by
  apply s.uAal pr de du
  ·intro j;fin_cases j
   ·simpa [localV] using div 2
   ·simpa [localV] using div 3
  ·intro j;fin_cases j
   ·exact div 0
   ·exact div 1
 rw[me,mul_comm (s.D*d)]
 exact mul_dvd_mul_left _ v
namespace Square
open ucb
variable {r:f.Rich} {g:s.Square} {p:Parts (s:=s) r}
theorem AbRow.uDyw {z:K} (y:AbRow g p z):
 loc (Twin.ueZ y.D)∣f.a z∧loc (Twin.ueZ y.D)^2∣f.b z:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have u (x:AlgebraicClosure K):
  v4 i x (loc (Twin.ueZ y.D))≤v4 i x (f.a z) ∧
  v4 i x (loc (Twin.ueZ y.D)^2)≤v4 i x (f.b z):=by
  rw[vpow i x (udS _)]
  by_cases h:0<v4 i x (loc (Twin.ueZ y.D))
  ·obtain ⟨a,b,_⟩:=y.w.u9E i x h
   rw[←y.b,vmul i x f.hn y.b_ne] at b
   rw[←y.a] at a
   have l:=congrArg (v4 i x) r.hl
   rw[vmul i x f.hn (AbRow.low (r:=r))] at l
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
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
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
def Square.DetCovered {s:f.udK} (g:s.Square) (U:Finset K):Prop :=
 ∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z) →
  ∀ B P:K[X],(∀z∈U,B∣f.b z) → (∀z∈U,P∣f.a z∧P^2∣f.b z) → g.t^2*(B*P^2)∣M.det
theorem primitiveSquare (hard:f.Hard) (ab:f.utM) (hq:q=1∨q=2) (hs:10000000000≤ S.card)
  (flat:∀i,s.T i=0) :
  (∃U:Finset K,∃sub:U⊆S,500000000≤ U.card∧(f.restrict sub).Dependent) ∨
  ∃s':f.udK,∃g:s'.Square,∃U⊆S,9000000000≤ U.card∧g.DetCovered U:=by
 obtain ⟨r,rf,rp⟩:=s.primitive flat
 obtain ⟨d,k,dn,eq,du⟩:=r.uAvE rf
 have de:d∣r.D:=⟨_,eq⟩
 obtain ⟨U,sub,large,da⟩:=r.clean_rows rp hq dn de du
 by_cases e:(f.restrict sub).Dependent
 ·have:=(natDegree_le_of_dvd de r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain ⟨A,an,rows⟩:=(f.restrict sub).uABw e
 have full (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z:=by
  obtain ⟨z,hz,g⟩:=rows i
  exact ⟨z,sub hz,g,da z hz⟩
 have dv:=r.det_cover rp de du A full
 have bd:=r.det_bounds A an (fun i => by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) dv
 let t:f.udK :=
  ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i => d*r.U i,fun i => d*r.V i,
   fun i => d*r.u i,fun i => d*r.v i,bd.2.1,bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,
   fun i => by rw[r.ui];ring,fun i => by rw[r.vi];ring⟩
 have td:t.D=(d*k)^2:=by change r.D*d=_;rw[eq];ring
 have tf (i:Fin 2):t.T i=0:=by
  change (r.D*d*(d*r.u i)).derivative=0
  have h:(r.D*r.u i).derivative=0:=rf i
  rw[show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
     uc9,h,zero_mul,mul_zero,zero_add]
 have full2 (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z∧f.roots52^2∣f.b z∧(1:K[X])∣f.a z:=by
  obtain ⟨z,hz,e,u⟩:=full i
  exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
 have strong:=r.det_extra rp de du A (f.roots52^2) 1 rfl full2 (isCoprime_one_right)
 rw[one_pow,mul_one] at strong
 have rn:=ne_zero_of_dvd_ne_zero an strong
 have hi:=natDegree_le_of_dvd strong an
 rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow,natDegree_pow] at hi
 rw[show 2*(2*f.roots52.natDegree)=4*f.roots52.natDegree by omega] at hi
 have mass:=t.mass60 hard (.inr ab) A an (fun i=>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) hi
 obtain ⟨g⟩:=t.uux mass (d*k) td tf
 have deg:=(natDegree_le_of_dvd de r.dn).trans r.dd
 refine ⟨t,g,U,sub,by omega,?_⟩
 intro M hm B P b p
 rw[←g.dn]
 refine r.uBlV rp de du M B P ?_
 intro i
 obtain ⟨z,hz,h⟩:=hm i
 exact ⟨z,sub hz,h,da z hz,b z hz,p z hz⟩
end
section
variable {F:Type*} [Field F] [CharP F 2]
theorem ueG.uABx {u:K→ K[X]} {i:ℕ} {T:Finset K} (ι:K →+* F) (hu:ueG S i u) (sub:T⊆S) (ne:T.Nonempty)
  (n:∀z∈T,u z≠0) (p:K[X]) :
  ∃ U⊆T,T.card≤ U.card+p.natDegree*i∧∀z∈U,∀w∈U,∀x∈(p.map ι).roots.toFinset,
   rootMultiplicity x ((u z).map ι)=rootMultiplicity x ((u w).map ι):=by
 have uAlS (p:K[X]):(p.map ι).roots.toFinset.card≤ p.natDegree:=by
  apply (Multiset.toFinset_card_le _).trans
  exact (card_roots' _).trans (natDegree_map ι).le
 let d (x:F) (z:K):=rootMultiplicity x ((u z).map ι)
 choose h hmem hmin using fun x:F => Finset.exists_min_image T (d x) ne
 let V (x:F):=T.filter fun z => d x (h x)<d x z
 have bd (x:F):(V x).card≤ i:=by
  by_contra! m
  have vs:V x⊆S:=(Finset.filter_subset _ _).trans sub
  have k:d x (h x)+1≤ d x (h x):=by
   apply (le_rootMultiplicity_iff (map_ne_zero (n _ (hmem x)))).mpr
   conv_rhs => rw[hu.interpolate vs m _ (sub (hmem x)),Polynomial.map_sum]
   apply Finset.dvd_sum
   intro z hz
   rw[Polynomial.map_mul]
   exact dvd_mul_of_dvd_right ((le_rootMultiplicity_iff
    (map_ne_zero (n _ (Finset.mem_filter.mp hz).1))).mp (Finset.mem_filter.mp hz).2) _
  omega
 let A:=((p.map ι).roots.toFinset).biUnion V
 have cap:A.card≤ p.natDegree*i:=by
  apply Finset.card_biUnion_le.trans
  have b:=Finset.sum_le_card_nsmul ((p.map ι).roots.toFinset) (fun x=>(V x).card) i (fun x _ => bd x)
  exact b.trans (Nat.mul_le_mul_right _ (uAlS p))
 have eq (w:K) (hw:w∈T\A) (x:F) (hx:x∈(p.map ι).roots.toFinset):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t => hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw x hx => (eq z hz x hx).trans (eq w hw x hx).symm⟩
/-- Outside the roots of one nonzero coefficient, all members of the
family have the largest degree attained on the original set. -/
theorem ueG.uAsy {u:K→K[X]} {n:ℕ} {U:Finset K}
 (hu:ueG S n u) (sub:U⊆S) (ne:U.Nonempty) (nz:∀z∈U,u z≠0):
 ∃V⊆U,U.card≤V.card+n∧∀z∈V,∀w∈V,(u z).natDegree=(u w).natDegree:=by
 obtain ⟨a,ha,mx⟩:=Finset.exists_max_image U (fun z=>(u z).natDegree) ne
 obtain ⟨P,pd,eq⟩:=hu (u a).natDegree
 have pn:P≠0:=by
  intro h
  have he:=eq a (sub ha)
  rw[coeff_natDegree,h,eval_zero] at he
  exact leadingCoeff_ne_zero.mpr (nz a ha) he
 have cap:P.roots.toFinset.card≤n:=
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
  {U:Finset K} (sub:U⊆S) (hs:9000000000≤ U.card)
  (i:K→+*F) (A:K[X]) (ad:A.natDegree≤5000000) :
  ∃W⊆U,3000000252≤ W.card∧∀z∈W,∀w∈W,∀x:F,0< v4 i x A →
   v4 i x (f.a z)=v4 i x (f.a w)∧v4 i x (f.b z)=v4 i x (f.b w) ∧
   v4 i x ((f.a z*(f.H*f.b z)).derivative)=v4 i x ((f.a w*(f.H*f.b w)).derivative):=by
 obtain ⟨V,vu,vc,va⟩:=pa.uABx i sub (Finset.card_pos.mp (by omega))
   (fun z hz => f.an z (sub hz)) A
 have vs:=vu.trans sub
 obtain ⟨T,tv,tc,tb⟩:=pb.uABx i vs (Finset.card_pos.mp (by omega))
   (fun z hz => mul_ne_zero f.hn (bn z (vs hz))) A
 have ts:=tv.trans vs
 obtain ⟨W,wt,wc,wq⟩:=(pa.mul pb).deriv.uABx i ts (Finset.card_pos.mp (by omega))
   (fun z hz => qn z (ts hz)) A
 have wv:=wt.trans tv
 have ws:=wv.trans vs
 refine ⟨W,wv.trans vu,by omega,?_⟩
 intro z hz w hw x ax
 have xm:x∈(A.map i).roots.toFinset:=by
  apply Multiset.mem_toFinset.mpr
  by_contra n
  change 0<(rootMultiplicity x (A.map i):ℤ) at ax
  rw[←count_roots,Multiset.count_eq_zero.mpr n] at ax
  omega
 have b:v4 i x (f.H*f.b z)=v4 i x (f.H*f.b w) :=
  congrArg (fun n:ℕ => (n:ℤ)) (tb z (wt hz) w (wt hw) x xm)
 rw[vmul i x f.hn (bn z (ws hz)),vmul i x f.hn (bn w (ws hw))] at b
 exact ⟨congrArg (fun n:ℕ => (n:ℤ)) (va z (wv hz) w (wv hw) x xm),add_left_cancel b,
   congrArg (fun n:ℕ => (n:ℤ)) (wq z hz w hw x xm)⟩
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
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i:K →+* F)
theorem vmax47 (x:F) (a:K[X]) (an:a≠0):v4 i x a≤ a.natDegree:=by
 have b:=natDegree_le_of_dvd (pow_rootMultiplicity_dvd (a.map i) x) (mapN i an)
 rw[natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_map] at b
 exact Int.ofNat_le.mpr b
theorem uCDS (W:Finset K) (sub:W⊆S) (hs:85≤ W.card)
  (pb:ueG S 84 (fun z=>f.H*f.b z)) (bn:∀z∈S,f.b z≠0)
  (T:K[X]) (tn:T≠0)
  (same:∀z∈W,∀w∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)=v4 i x (f.b w)) :
  ∃ B:K[X],B≠0∧(∀z∈S,B∣f.b z) ∧
   ∀z∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)≤ v4 i x B:=by
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0< W.card by omega)
 let B:=EuclideanDomain.gcd (f.b y) (T^366488)
 have byn:=bn y (sub hy)
 have n:B≠0:=fun h=> byn (EuclideanDomain.gcd_eq_zero_iff.mp h).1
 have dv:B∣f.b y:=EuclideanDomain.gcd_dvd_left _ _
 have dc:∀z∈W,B∣f.b z:=by
  intro z hz
  apply utX i n
  intro x _
  by_cases h:0< v4 i x T
  ·rw[same z hz y hy x h]
   exact vdvd i x byn dv
  have d:B∣T^366488:=EuclideanDomain.gcd_dvd_right _ _
  have a:=vdvd i x (pow_ne_zero _ tn) d
  rw[vpow i x tn] at a
  have:=vnn i x (f.b z)
  omega
 refine ⟨B,n,?_,?_⟩
 ·intro z hz
  apply (mul_dvd_mul_iff_left f.hn).mp
  have e:=pb.interpolate sub (by omega) z hz
  rw[e]
  exact Finset.dvd_sum fun u hu => dvd_mul_of_dvd_right (mul_dvd_mul_left _ (dc u hu)) _
 intro z hz x h
 rw[same z hz y hy x h]
 have bd:=(vmax47 i x _ byn).trans (Int.ofNat_le.mpr (f.bd y (sub hy)))
 have g:At4 i x B (v4 i x (f.b y)):=by
  rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (f.b y) (T^366488)]
  exact (((a4 i x _).mul (a40 i x _)).weaken (by omega)).add
   ((((a4 i x T).pow 366488).mul (a40 i x _)).weaken (by omega))
 exact g n
end
section
private theorem uBSy {d:K[X]} (A:Matrix (Fin 4) (Fin 4) K[X])
  (an:A.det≠0) (rows:∀ i,∃z∈S,A i=f.row z)
  (div:s.D*d∣A.det) (data:∀z∈S,AbRow g p z) (κ:ℕ)
  (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ) :
  (s.D*d).natDegree+2*r.l.natDegree≤4*κ ∧
  (∀ i,(d*s.U i).natDegree≤(2097148+4*κ)-2*r.l.natDegree) ∧
  (∀ i,(d*s.V i).natDegree+2*r.l.natDegree≤(4194300+4*κ)):=by
 choose z hz e using rows
 have kin:=st _ (hz 0)
 have kl:r.l.natDegree≤κ:=by omega
 let L:=r.l.natDegree
 have ll:L≤98659:=(data _ (hz 0)).acaps.2.1
 let B:Fin 4 → K[X]:=fun i => f.c (z i)
 let W:Fin 4 → ℕ := ![κ-L,κ-L,κ,κ]
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn AbRow.low,udu] at hn
 have n:f.H.natDegree+L=2097152:=hn
 have bands (i:Fin 4):(f.a (z i)).natDegree+L≤κ ∧
   (f.b (z i)).natDegree≤κ∧(B i).natDegree+L≤(4194300+κ):=by
  let y:=data (z i) (hz i)
  have pr:cost y.D+r.l.natDegree=κ:=st _ (hz i)
  have sh:=y.w.cap.short
  rw[←y.lh] at sh
  have v:=(y.w.u4d y.unpaid).2.2.2.2.1
  have bg:=congrArg natDegree y.b
  rw[natDegree_mul f.hn y.b_ne] at bg
  obtain ⟨ta,tb,tc⟩:=degABC y.D
  norm_num[wY] at ta tb tc
  unfold B L
  rw[y.a,y.q0]
  omega
 have bounds (i j:Fin 4):(A i j).natDegree≤ W j:=by
  rw[e]
  have aux (n:ℕ) {p:K[X]}:(C ((z i)^q)^n*p).natDegree≤ p.natDegree:=by
   apply natDegree_mul_le.trans
   rw[←map_pow,natDegree_C,zero_add]
  obtain ⟨a,b,_⟩:=bands i
  have ad:(f.a (z i)).natDegree≤κ-L:=by omega
  fin_cases j
  ·exact ad
  ·exact (aux 4).trans ad
  ·exact b
  ·exact (aux 2).trans b
 have cr (j:Fin 4):(A.cramer B j).natDegree+(if j.val<2 then 2 else 3)*L≤(4194300+4*κ):=by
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
 have m (i:Fin 4):A i ⬝ᵥ s.mainV=s.D*B i:=by rw[e];exact s.main_eq _ (hz i)
 have c:=det_degree A W bounds
 rw[Fin.sum_univ_four] at c
 have dv:=(natDegree_le_of_dvd div an).trans c
 have d0:(s.D*d).natDegree+2*L≤4*κ:=by norm_num[W] at dv;omega
 obtain ⟨u,ue⟩:=div
 have un:u≠0:=by intro h;rw[ue,h,mul_zero] at an;exact an rfl
 have deg (j:Fin 4):(d*s.mainV j).natDegree+(if j.val<2 then 2 else 3)*L≤(4194300+4*κ):=by
  have g:=u1r A B s.mainV s.D m j
  rw[ue,mul_assoc s.D,mul_assoc s.D] at g
  have g:=mul_left_cancel₀ s.dn g
  have dg:=cr j
  rw[←g,show d*u*s.mainV j=u*(d*s.mainV j) by ring] at dg
  by_cases h:d*s.mainV j=0
  ·rw[h,natDegree_zero];split<;>omega
  rw[natDegree_mul un h] at dg
  omega
 have low (p:K[X]) (h:(d*(f.H*p)).natDegree+3*L≤(4194300+4*κ)) :
    (d*p).natDegree≤(2097148+4*κ)-2*L:=by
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
theorem uDym (data:∀z∈S,AbRow g p z) (κ:ℕ) (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ) (U:Finset K) (sub:U⊆S) (hs:9000000000≤ U.card)
  (det:g.DetCovered U) (nf:¬(f.restrict sub).Dependent)
  (B:K[X]) (bn:B≠0) (bd:∀M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z) → g.t^2*B∣M.det) :
  2*(g.t.natDegree+r.l.natDegree)+B.natDegree≤4*κ∧B.natDegree≤417374 ∧
  (∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤(4194300+4*κ)) ∧
  ∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree≤(2097148+4*κ):=by
 obtain ⟨A,an,row⟩:=(f.restrict sub).uABw nf
 have full:∀i,∃z∈U,A i=f.row z:=by
  intro i;obtain ⟨z,h,e⟩:=row i;exact ⟨z,h,e⟩
 have d:=bd A full
 rw[←g.dn] at d
 obtain ⟨dv,du,db⟩:=uBSy g p _ an (fun j=>by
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
  rw[←e,natDegree_mul (mul_ne_zero (pow_ne_zero _ bn) (pow_ne_zero _ f.hn)) hi,
   natDegree_mul (pow_ne_zero _ bn) (pow_ne_zero _ f.hn),natDegree_pow,natDegree_pow,natDegree_pow] at a
  have b:=natDegree_mul_le (p:=s.D*B) (q:=B*s.V i)
  have v:=db i
  have hn:=congrArg natDegree r.hl
  rw[natDegree_mul f.hn AbRow.low,udu] at hn
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  have wt:=(data z (sub hz)).w.uAnS
  have ki:=st z (sub hz)
  have sh:=(data z (sub hz)).w.width63
  have v3:=((data z (sub hz)).w.u4d (data z (sub hz)).unpaid).2.2.2.2.1
  rw[←(data z (sub hz)).lh] at wt sh
  have exact_cap:κ≤366488:=by omega
  omega
 ·intro z
  have d:B*(g.nz z)^2=part (fun i=>B*s.U i) (C (z^q)^2):=by rw[←g.nz_sq,part,part];ring
  have u:=part_deg du (z^q) 2
  by_cases h:g.nz z=0
  ·rw[h,natDegree_zero];omega
  rw[←d,natDegree_mul bn (pow_ne_zero _ h),natDegree_pow] at u;omega
namespace Parts
variable (B:K[X]) (κ:ℕ) (bn0:B≠0) (db:∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤(4194300+4*κ))
include g bn0 db
theorem uBTH (i:Fin 2) (an:p.A i≠0) :
  2*2097152+4*(p.A i).natDegree+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+(4194300+4*κ):=by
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
theorem uADs (i:Fin 2) (bn:p.B i≠0) :
  4*(p.B i).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have wd:(r.l*s.W i).natDegree≤721516:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=ab_small _ _ _ (p.eq i) wd bn
 have e:=p.uBTH g B κ bn0 db i h.1
 omega
theorem bz48 {z:K} (y:AbRow g p z) :
  4*(p.BB z).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have emin:2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_contra! h
  have e (i:Fin 2):p.B i=0:=by
   by_contra n
   have:=p.uADs g B κ bn0 db i n
   omega
  apply y.bb
  simp[BB,part,e]
 have bd (i:Fin 2):4*(p.B i).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_cases v:p.B i=0
  ·rw[v,natDegree_zero];exact emin
  ·exact p.uADs g B κ bn0 db i v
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
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i:K →+* F)
structure Batch (g:s.Square) (p:Parts (s:=s) r) (i:K→+*F) where
 W:Finset K
 card:3000000000≤ W.card
 row:∀z∈W,AbRow g p z
 k:Root4
 y:K
 hy:y∈S
 T:K[X]
 sp:T=Ndom*g.t*p.FF y
 sameA:∀z∈W,∀w∈W,∀x:F,0< v4 i x T → v4 i x (f.a z)=v4 i x (f.a w)
 same:∀z∈W,∀w∈W,∀x:F,0< v4 i x T →
  v4 i x (f.b z)=v4 i x (f.b w) ∧
  v4 i x (f.a z*(f.H*f.b z)).derivative=v4 i x (f.a w*(f.H*f.b w)).derivative
 B:K[X]
 bn:B≠0
 bv:∀z∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)≤ v4 i x B
 κ:ℕ
 orders:∀z,∀h:z∈W,∀w,∀hw:w∈W,(row z h).D.k=(row w hw).D.k
 sameκ:∀z,∀h:z∈W,cost (row z h).D+r.l.natDegree=κ
 cap:2*(g.t.natDegree+r.l.natDegree)+B.natDegree≤4*κ
 bc:B.natDegree≤417374
 vd:∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤4194300+4*κ
 ud:∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree≤2097148+4*κ
 uig:∀z,∀hz:z∈W,∀x:F,0<v4 i x T →
  v4 i x (f.b z)+2*v4 i x (loc (Twin.ueZ (row z hz).D))≤v4 i x B
 det60:∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈W,M i=f.row z) → g.t^2*B∣M.det
 stable68:∀z∈W,∀w∈W,(f.b z).natDegree=(f.b w).natDegree∧
   (f.a z*(f.H*f.b z)).derivative.natDegree=(f.a w*(f.H*f.b w)).derivative.natDegree
 pa73:ueG S 84 f.a
 pb73:ueG S 84 (fun z=>f.H*f.b z)
 commonB73:∀x:F,(∀z∈S,f.b z≠0→0<v4 i x (f.b z))→0<v4 i x B
include g p in
theorem uBU4 (U:Finset K) (sub:U⊆S) (hs:9000000000≤ U.card)
  (det:g.DetCovered U) (nf:¬(f.restrict sub).Dependent)
  (pa:ueG S 84 f.a) (pb:ueG S 84 (fun z=>f.H*f.b z))
  (data:∀z∈S,AbRow g p z) (κ:ℕ)
  (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ)
  (ord:∀z,∀h:z∈S,∀w,∀hw:w∈S,(data z h).D.k=(data w hw).D.k):Nonempty (Batch g p i):=by
 obtain ⟨y,sy⟩:=Finset.card_pos.mp (show 0< U.card by omega)
 have hy:=sub sy
 let T:=Ndom*g.t*p.FF y
 have tn:T≠0:=mul_ne_zero (mul_ne_zero ndomN g.tn) (p.fn g _ hy)
 have td:T.natDegree≤4000000:=by
  have d:=natDegree_mul_le (p:=Ndom) (q:=g.t)
  rw[udu] at d
  have q:=p.fdz g (data y hy)
  have t:=g.td
  exact natDegree_mul_le.trans (by omega)
 have bn (z:K) (h:z∈S):=(data z h).b_ne
 have qn (z:K) (h:z∈S):(f.a z*(f.H*f.b z)).derivative≠0:=by
  rw[←(data z h).qeq];exact pow_ne_zero _ (data z h).qn
 let T1:=T*f.b y
 have t1n:T1≠0:=mul_ne_zero tn (bn y hy)
 have t1d:T1.natDegree≤5000000:=by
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
  (fun z hz w hw x xx => (e z hz w hw x xx).2.1)
 let P:=loc (Twin.ueZ (data y hy).D)
 have sameP (z:K) (hz:z∈S):loc (Twin.ueZ (data z hz).D)=P:=by
  unfold P Twin.ueZ
  rw[ord z hz y hy]
 have dd (M:Matrix (Fin 4) (Fin 4) K[X]) (h:∀i,∃z∈U,M i=f.row z):g.t^2*(B*P^2)∣M.det:=by
  refine det M h B P (fun z hz=>d z (sub hz)) ?_
  intro z hz
  rw[←sameP z (sub hz)]
  exact (data z (sub hz)).uDyw
 have pn:P≠0:=udS _
 have bp:=mul_ne_zero n (pow_ne_zero 2 pn)
 obtain ⟨cap,bc,vd,ud⟩:=g.uDym p data κ st U sub hs det nf _ bp dd
 obtain ⟨k⟩:=root4
 refine ⟨⟨W,by omega,fun z hz=>data z (ws hz),k,y,hy,T,rfl,?_,?_,B*P^2,bp,?_,κ,fun z hz w hw=>ord z (ws hz) w (ws hw),fun z hz=>st z (ws hz),cap,bc,vd,ud,?_,?_,?_,pa,pb,?_⟩⟩
 ·exact fun z hz w hw x xx => (e z hz w hw x (more x xx)).1
 ·exact fun z hz w hw x xx => (e z hz w hw x (more x xx)).2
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
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
def u (z:K):=if h:z∈b.W then (b.row z h).u b.k else 0
def β (z:K):=if h:z∈b.W then (b.row z h).β else 0
def m (z:K):=if h:z∈b.W then (b.row z h).m else 0
def A (z:K):=if h:z∈b.W then (b.row z h).A else 0
theorem sub:b.W⊆S:=fun _ h => (b.row _ h).hz
theorem ue {z:K} (h:z∈b.W):b.u z=(b.row z h).u b.k:=dif_pos h
theorem βe {z:K} (h:z∈b.W):b.β z=(b.row z h).β:=dif_pos h
theorem me {z:K} (h:z∈b.W):b.m z=(b.row z h).m:=dif_pos h
theorem ae {z:K} (h:z∈b.W):b.A z=(b.row z h).A:=dif_pos h
theorem udg {z:K} (h:z∈b.W):(b.u z).natDegree≤123548:=by
 rw[b.ue h];exact ((b.row z h).bcaps b.k).1
theorem βdg {z:K} (h:z∈b.W):(b.β z).natDegree≤123548:=by
 rw[b.βe h];exact ((b.row z h).bcaps b.k).2.1
theorem βn {z:K} (h:z∈b.W):b.β z≠0:=by rw[b.βe h];exact (b.row z h).bn
theorem mn {z:K} (h:z∈b.W):b.m z≠0:=by rw[b.me h];exact (b.row z h).mn
theorem uty (z:K) (hz:z∈b.W):
  1000*(b.κ:ℤ)+275*(r.l.natDegree:ℤ)≤315708000+1200*(b.row z hz).D.n3:=by
 have h:=(b.row z hz).w.wr72
 rw[←(b.row z hz).lh] at h
 have st:=b.sameκ z hz
 omega
theorem meas (z:K) (hz:z∈b.W) :
  Measure (g.t.natDegree+r.l.natDegree) b.B.natDegree (b.row z hz).J.natDegree
   (b.row z hz).Δ.natDegree (over47 (b.row z hz).σ) (b.β z).natDegree
   (b.row z hz).E.natDegree (p.BB z).natDegree b.κ r.l.natDegree (b.row z hz).D.n3:=by
 let v:=b.row z hz
 have d:=(v.joint b.k).1
 have l:=v.big b.k (b.ud z)
 have k:=p.bz48 g b.B b.κ b.bn b.vd v
 have a:=b.βdg hz
 rw[b.βe hz] at a
 rw[b.βe hz]
 have st:cost v.D+r.l.natDegree=b.κ:=b.sameκ z hz
 have raw:=v.w.cap.raw
 have sh:=v.w.cap.short
 have s63:=v.w.width63
 rw[←v.lh] at s63
 have sy:=v.w.cap.syz
 have high:=v.w.cap.high
 have wt:=v.w.uAnS
 have ac:=v.acaps
 change Measure _ _ v.J.natDegree v.Δ.natDegree (over47 v.σ) v.β.natDegree v.E.natDegree _ _ _ v.D.n3
 rw[←v.lh] at sh wt sy raw
 rw[←v.dd2,natDegree_pow] at sy raw
 change (3:ℤ)*v.D.n3≤ v.E.natDegree at high
 constructor
 ·omega
 ·exact_mod_cast b.cap
 ·exact_mod_cast b.bc
 ·omega
 ·exact_mod_cast a
 ·exact_mod_cast k
 ·exact_mod_cast l
 ·have un:=v.unpaid
  unfold uwT at un
  have dcap:(uby.denominator (v.D.gj 2)).natDegree≤cost v.D:=by
   have g:=Twin.unP _ v.D.ucc;have a:=(degABC v.D).1;omega
  have card:(loc (low v.D)).natDegree=v.D.n0+v.D.n1:=by rw[loc_deg,low_card]
  have hc:(cost v.D:ℤ)=(v.D.W_F:ℤ)-5242874:=by
   have low:=v.D.hWF_lo
   change 5242875≤v.D.W_F+1 at low
   change ((v.D.W_F+1-5242875:ℕ):ℤ)=(v.D.W_F:ℤ)-5242874
   omega
  have hrl:r.l.natDegree=v.D.n0+v.D.n1:=by rw[v.lh,card]
  clear * - st sh s63 high sy ac un dcap hc hrl
  omega
 ·omega
 ·unfold AbRow.E
  omega
 ·have u:=(v.u7Z b.k).2
  omega
end Batch
end
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
section
theorem uAhR {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
  (ht:0< v4 i x b.T) :
  2*v4 i x (b.row z hz).Δ+5*v4 i x (loc (Twin.ueZ (b.row z hz).D))≤4*v4 i x (b.A w)+v4 i x b.B:=by
 let y:=b.row z hz
 have h0:=(b.row w hw).vqa i x
 rw[←b.ae hw] at h0
 have d:=vdvd i x y.qn y.qd
 have rr:=(b.same z hz w hw x ht).2
 rw[←y.qeq,vpow i x y.qn] at rr
 have u:=vnn i x r.l
 have v:=vnn i x (b.row w hw).E
 have e:=b.bv w hw x ht
 change 2*v4 i x y.Δ+5*v4 i x (loc (Twin.ueZ y.D))≤_
 have q:v4 i x y.Δ+v4 i x (loc (Twin.ueZ y.D))≤v4 i x y.Q:=by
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
  have lim:=((b.row w hw).w.uAkg i x (b.row w hw).c trw).1
  have o:=vnn i x (loc (off (b.row w hw).σ))
  have eq:=(Twin.ukH i x tr).2
  change _≤v4 i x (b.row w hw).E at lim
  omega
 omega
theorem inside {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
  (ht:0< v4 i x b.T) :
  2*v4 i x (b.row z hz).Δ≤4*v4 i x (b.A w)+v4 i x b.B:=by
 have:=b.uAhR hz hw x ht
 have:=vnn i x (loc (Twin.ueZ (b.row z hz).D))
 omega
theorem outside_flux {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) :
  4*v4 i x (b.row z hz).Δ+2*v4 i x (b.row z hz).J≤8*v4 i x (p.BB z)+5*v4 i x (b.row z hz).E:=by
 have n:=p.fn g _ b.hy
 have m:=p.fn g _ (b.sub hz)
 have f0:=vnn i x (p.FF b.y)
 have t:=vnn i x g.t
 have u:=vnn i x Ndom
 rw[b.sp,vmul i x (mul_ne_zero ndomN g.tn) n,vmul i x ndomN g.tn] at ht
 have d:=(b.row z hz).moving_flux i x (by omega) (by omega) m
 have dv:p.FF z∣p.FF b.y*p.BB z:=⟨_,(p.pair g _ _).symm⟩
 have e:=vdvd i x (mul_ne_zero n (b.row z hz).bb) dv
 rw[vmul i x n (b.row z hz).bb] at e
 omega
theorem outside {z:K} (hz:z∈b.W) (x:F) (ht:v4 i x b.T=0) :
  4*v4 i x (b.row z hz).Δ+2*v4 i x (b.row z hz).J≤8*v4 i x (p.BB z)+3*v4 i x (b.row z hz).E+2*v4 i x (Twin.core47 (f.a z)):=by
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
theorem uuz {z:K} (hz:z∈b.W) (x:F) :
  let T:=v4 i x (loc (Twin.ueZ (b.row z hz).D))
  T≤ v4 i x Ndom∧3*T≤ v4 i x (b.row z hz).E:=by
 let y:=b.row z hz
 change v4 i x (loc (Twin.ueZ y.D))≤_∧3*v4 i x (loc (Twin.ueZ y.D))≤ v4 i x y.w.E
 by_cases h:0< v4 i x (loc (Twin.ueZ y.D))
 ·have:=Twin.ukH i x h
  have:=y.w.uAkg i x y.c h
  have:=vnn i x (loc (off y.σ))
  omega
 have:=vnn i x Ndom
 have:=vnn i x y.w.E
 omega
theorem u9A {z:K} (hz:z∈b.W) (x:F) (h:0<v4 i x b.T)
  (trp:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))) :
  2≤v4 i x (f.b z)∧(v4 i x (b.row z hz).E=3 → 3≤v4 i x (f.b z)):=by
 let y:=b.row z hz
 have gj:=(y.w.u9E i x trp).2.1
 rw[←y.b,vmul i x f.hn y.b_ne] at gj
 have l:=Twin.uAiL i x trp
 rw[←y.lh] at l
 have hl:=congrArg (v4 i x) r.hl
 rw[vmul i x f.hn (AbRow.low (r:=r))] at hl
 have:=Twin.ukH i x trp
 have:=b.bv z hz x h
 refine ⟨by omega,?_⟩
 intro em
 have m:=((y.w.uAkg i x y.c trp).2 em).2
 have:=y.vmn i x
 have:=y.vmb i x
 change v4 i x y.E=3 at em
 omega
theorem uACX {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
  (ht:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))) :
  3≤v4 i x (b.row w hw).E∧1≤v4 i x (b.A w)∧1≤v4 i x (b.β w):=by
 have same:Twin.ueZ (b.row z hz).D=Twin.ueZ (b.row w hw).D:=by
  unfold Twin.ueZ
  rw[b.orders z hz w hw]
 rw[same] at ht
 have pw:3≤v4 i x (b.row w hw).E:=by
  have:=b.uuz hw x
  omega
 refine ⟨pw,?_⟩
 let y:=b.row w hw
 rw[b.ae hw,b.βe hw]
 change 1≤v4 i x y.A∧1≤v4 i x y.β
 have pd:=((a40 i x (f.a w)).mul (a4 i x y.E)).deriv
 have bd:y.β^4=(f.a w*y.E).derivative:=by
  rw[y.a,AbRow.E,AbRow.β,←y.w.js,y.c.jj,←pow_mul]
 rw[←bd] at pd
 have vb:=pd (pow_ne_zero 4 y.bn)
 rw[vpow i x y.bn] at vb
 have va:=vtri i x (pow_ne_zero 4 y.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en)
  (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) y.c.a4
 rw[vpow i x y.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.ucc) y.w.en,
   vmul i x (C_ne_zero.mpr y.w.mn) y.D.ucc,vconst,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at va
 have:=vnn i x (y.D.gj 2)
 have:=vnn i x Ndom
 change 3≤v4 i x y.w.E at pw
 change 0+v4 i x y.w.E-1≤_ at vb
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
def point (q:ℕ) (u β:K→ K[X]) (z:K):Fin 4 → K[X] :=
 ![u z,C (z^q)*u z,β z,C (z^q)*β z]
theorem unit_diff (hq:q=1∨q=2) {y z:K} (ne:y≠z):IsUnit (C (y^q)-C (z^q)):=by
 have sq:(C (y^q)-C (z^q))^2=zc47 q y-zc47 q z:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,sub_eq_add_neg,CharTwo.neg_eq]
  rfl
 have h:=uoh hq ne
 rw[←sq,pow_two] at h
 exact isUnit_of_mul_isUnit_left h
private theorem update_eq (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4 → K[X]) :
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem adj_bound (A:Matrix (Fin 4) (Fin 4) K[X]) (i j:Fin 4)
  (ad:∀ l k,(A l k).natDegree≤123548) :
  (A.transpose.adjugate i j).natDegree≤467264:=by
 let row:Fin 4 → K[X]:=fun k => if j=k then 1 else 0
 have u:=update_eq A i row
 have w:A.transpose.adjugate i ⬝ᵥ row=A.transpose.adjugate i j:=by
  simp[dotProduct,row]
 rw[w] at u
 rw[←u]
 rw[← Matrix.det_transpose]
 apply (det_degree _ (fun h=>if h=i then 0 else 123548) ?_).trans (by
  rw[Fin.sum_univ_four]
  fin_cases i <;> decide)
 intro l k
 rw[Matrix.transpose_apply]
 by_cases e:k=i
 ·subst k
  rw[Matrix.updateRow_self]
  unfold row
  split <;> simp
 rw[Matrix.updateRow_ne e,if_neg e]
 exact ad _ _
def Kernel (q:ℕ) (S:Finset K) (u β:K→ K[X]):Prop :=
 ∃a b c d:K[X],(a≠0∨b≠0∨c≠0∨d≠0)∧(a*d+b*c).natDegree≤934528 ∧
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
private theorem update {u β:K→ K[X]} (no:¬Kernel q S u β)
  (A:Matrix (Fin 4) (Fin 4) K[X]) (an:A.det≠0) (i:Fin 4)
  (ad:∀ l k,(A l k).natDegree≤123548) :
  ∃ z∈S,(A.updateRow i (point q u β z)).det≠0:=by
 let L:=A.transpose.adjugate i
 have hn:L 2≠0∨L 3≠0∨L 0≠0∨L 1≠0:=by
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
 ·have d (k:Fin 4):(L k).natDegree≤467264:=adj_bound A i k ad
  exact (natDegree_add_le _ _).trans (max_le
   (natDegree_mul_le.trans (Nat.add_le_add (d 2) (d 1)))
   (natDegree_mul_le.trans (Nat.add_le_add (d 3) (d 0))))
 intro z hz
 have e:=h z hz
 rw[update_eq] at e
 change L ⬝ᵥ point q u β z=0 at e
 simp[dotProduct,Fin.sum_univ_four,point,-map_pow] at e
 linear_combination e-β z*(L 2+C (z^q)*L 3)*CharTwo.two_eq_zero (R:=K[X])
theorem uCRr {u β:K→ K[X]} (ud:∀z∈S,(u z).natDegree≤123548)
  (bd:∀z∈S,(β z).natDegree≤123548)
  (det:∀ w:Fin 4→ K,(∀i,w i∈S) → (Matrix.of fun i:Fin 4 => point q u β (w i)).det=0) :
  Kernel q S u β:=by
 by_contra no
 have get (m:ℕ) (hm:m≤4) :
   ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0 ∧
    (∀ l k,(A l k).natDegree≤123548)∧∀ i:Fin 4,i.val< m → ∃ z∈S,A i=point q u β z:=by
  induction m with
  | zero =>
   refine ⟨1,by rw[Matrix.det_one]; exact one_ne_zero,?_,fun i hi => by omega⟩
   intro i j
   rw[Matrix.one_apply]; split<;>simp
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
     have:i.val≠m:=fun e => h (Fin.ext e)
     omega
    obtain ⟨y,hy,e⟩:=old i lt
    exact ⟨y,hy,(Matrix.updateRow_ne h).trans e⟩
 obtain ⟨A,n,_,e⟩:=get 4 le_rfl
 choose z hz ze using fun i:Fin 4 => e i i.isLt
 have eq:A=Matrix.of fun i:Fin 4 => point q u β (z i):=by
  ext i j:2
  rw[ze i];rfl
 exact n (eq.symm ▸ det z hz)
end
section
def Good (q:ℕ) (S:Finset K) (u β:K→ K[X]) (k:ℕ):Prop :=
 ∃a b c d:K[X],a*d+b*c≠0∧(a*d+b*c).natDegree=k ∧
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
def Primitive (a b c d:K[X]):Prop :=
 ∀r:K[X],r∣a → r∣b → r∣c → r∣d → IsUnit r
theorem primitive {u β:K→ K[X]} {k:ℕ} (h:Good q S u β k) :
  ∃a b c d:K[X],a*d+b*c≠0∧(a*d+b*c).natDegree≤ k∧Primitive a b c d ∧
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
 have rn:r≠0:=by intro n; simp[n] at ne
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
theorem two_points (a b g x y:K[X]) (ne:IsUnit (x-y))
  (p:g∣a+x*b) (r:g∣a+y*b):g∣a∧g∣b:=by
 have t:g∣(x-y)*b:=by rw[show (x-y)*b=(a+x*b)-(a+y*b) by ring];exact dvd_sub p r
 have gb:=ne.dvd_mul_left.mp t
 exact ⟨by simpa only [add_sub_cancel_right] using dvd_sub p (dvd_mul_of_dvd_right gb x),gb⟩
theorem generic (hq:q=1∨q=2) (S:Finset K) {a b c d:K[X]} (dn:a*d+b*c≠0)
  (pr:Primitive a b c d) :
  ∃V⊆S,S.card≤ V.card+(a*d+b*c).natDegree ∧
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
  obtain ⟨ra,rb⟩:=two_points a b r _ _ (unit_diff hq ne) (rz.trans (ga _)) (rw0.trans (ga _))
  obtain ⟨rc,rd⟩:=two_points c d r _ _ (unit_diff hq ne) (rz.trans (gd _)) (rw0.trans (gd _))
  exact EuclideanDomain.gcd_isUnit_iff.mp (pr r ra rb rc rd)
 have pos (z:K) (hz:z∈E):1≤(G z).natDegree:=by
  by_contra! h
  apply (Finset.mem_filter.mp hz).2
  apply EuclideanDomain.gcd_isUnit_iff.mp
  change IsUnit (G z)
  apply isUnit_iff_degree_eq_zero.mpr
  rw[degree_eq_natDegree (nz z),show (G z).natDegree=0 by omega]
  rfl
 have dvd:(∏ z∈E,G z)∣a*d+b*c:=by
  apply Finset.prod_dvd_of_coprime _ (fun z _ => gdet z)
  exact fun z _ w _ h => cop z w h
 have cap:=natDegree_le_of_dvd dvd dn
 rw[natDegree_prod _ _ (fun z _ => nz z)] at cap
 have size:=(Finset.sum_le_sum pos).trans cap
 simp only[Finset.sum_const,nsmul_eq_mul,mul_one] at size
 refine ⟨S\E,Finset.sdiff_subset,?_,?_⟩
 ·exact Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add (le_refl _) size)
 intro z hz
 obtain ⟨h,n⟩:=Finset.mem_sdiff.mp hz
 exact by_contra fun bad => n (Finset.mem_filter.mpr ⟨h,bad⟩)
end
end Mob47
namespace Mob47
theorem project {u β:K→ K[X]} {a b c d:K[X]}
  (hq:q=1∨q=2) (hs:2200000000≤ S.card) (bn:∀z∈S,β z≠0)
  (n:a≠0∨b≠0∨c≠0∨d≠0) (zero:a*d+b*c=0)
  (eq:∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)) :
  ∃V⊆S,2190000000≤ V.card∧∃A D:K[X],IsCoprime A D ∧
    ∀z∈V,u z*D=β z*A:=by
 let E:=S.filter fun z=>c+C (z^q)*d=0
 have small:E.card≤1:=by
  refine Finset.card_le_one.mpr fun z hz w hw => ?_
  by_contra ne
  obtain ⟨xz,cz⟩:=Finset.mem_filter.mp hz
  obtain ⟨xw,cw⟩:=Finset.mem_filter.mp hw
  have ax (x:K) (hx:x∈S) (cx:c+C (x^q)*d=0):a+C (x^q)*b=0:=by
   have ex:=eq x hx
   rw[cx,mul_zero] at ex
   exact (mul_eq_zero.mp ex.symm).resolve_left (bn x hx)
  have cd:=two_points c d 0 _ _ (unit_diff hq ne) (zero_dvd_iff.mpr cz) (zero_dvd_iff.mpr cw)
  have ab:=two_points a b 0 _ _ (unit_diff hq ne) (zero_dvd_iff.mpr (ax _ xz cz))
   (zero_dvd_iff.mpr (ax _ xw cw))
  simp only[zero_dvd_iff] at cd ab
  simp[ab,cd] at n
 let V:=S\E
 have cap:S.card≤ V.card+E.card:=Finset.card_le_card_sdiff_add_card
 have nz (z:K) (hz:z∈V):c+C (z^q)*d≠0:=by
  obtain ⟨m,r⟩:=Finset.mem_sdiff.mp hz
  exact fun e => r (Finset.mem_filter.mpr ⟨m,e⟩)
 obtain ⟨w,hw⟩:=Finset.card_pos.mp (show 0< V.card by omega)
 obtain ⟨g,A,D,gn,cp,ag,dg⟩ :=
  split_pair (A:=a+C (w^q)*b) (B:=c+C (w^q)*d) (Or.inr (nz w hw))
 refine ⟨V,Finset.sdiff_subset,by omega,A,D,cp,?_⟩
 intro z hz
 have ad:=(eq_neg_of_add_eq_zero_left zero).trans (CharTwo.neg_eq _)
 have old:=eq z (Finset.mem_sdiff.mp hz).1
 apply mul_left_cancel₀ gn
 rw[mul_left_comm g (u z),mul_left_comm g (β z),←ag,←dg]
 apply mul_left_cancel₀ (nz z hz)
 linear_combination (c+C (w^q)*d)*old+β z*(C (w^q)-C (z^q))*ad
theorem scalar {a b u β:K[X]} (cp:IsCoprime a b) (eq:u*b=β*a)
  (bn:β≠0) (gd:∀e:K[X],e∣u → e∣β → e.natDegree≤54032) :
  ∃m:K[X],m.natDegree≤54032∧u=m*a∧β=m*b∧∀D:K[X],D∣u→D∣β→D∣m:=by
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
theorem uCXj (hq:q=1∨q=2) {U:Finset K} (hs:2200000000≤ U.card)
  (u β:K→ K[X]) (bn:∀z∈U,β z≠0) (ud:∀z∈U,(u z).natDegree≤123548)
  (bd:∀z∈U,(β z).natDegree≤123548)
  (gd:∀z∈U,∀e:K[X],e∣u z → e∣β z → e.natDegree≤54032)
  (det:∀ w:Fin 4→ K,(∀i,w i∈U) → (Matrix.of fun i:Fin 4 =>
   ![u (w i),C ((w i)^q)*u (w i),β (w i),C ((w i)^q)*β (w i)]).det=0) :
  ∃ V⊆U,2190000000≤ V.card∧∃ a b c d:K[X],∃m:K→ K[X],
   (∀z∈V,(m z).natDegree≤54032∧u z=m z*(a+C (z^q)*b)∧β z=m z*(c+C (z^q)*d)) ∧
   ((b=0∧d=0)∨a*d+b*c≠0) ∧ (∀z∈V,∀D:K[X],D∣u z→D∣β z→D∣m z):=by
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
 have pt (z:K) (hz:z∈V) :=
  Mob47.scalar (cp z hz) (ee z (vu hz)) (bn z (vu hz)) (gd z (vu hz))
 choose! m md ma mb mg using pt
 exact ⟨V,vu,by omega,a0,b0,c0,d0,m,fun z hz => ⟨md z hz,ma z hz,mb z hz⟩,Or.inr n0,mg⟩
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
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
section
theorem sumA {J:Type*} (x:F) (P:J → K[X]) (V:Finset J) (n:ℤ)
  (e:∀j∈V,At4 i x (P j) n):At4 i x (∑j∈V,P j) n:=by
 induction V using Finset.induction_on with
 | empty => intro h;simp at h
 | @insert a V ha ih =>
  rw[Finset.sum_insert ha]
  exact (e a (Finset.mem_insert_self _ _)).add (ih fun j hj=>e j (Finset.mem_insert_of_mem hj))
theorem detA (x:F) (R:Matrix (Fin 4) (Fin 4) K[X]) (n t:ℤ)
  (e:∀j,At4 i x (R j 0) n) (h:∀j,At4 i x (R j 1) n)
  (u:∀j,At4 i x (R j 2) t) (v:∀j,At4 i x (R j 3) t) :
  At4 i x R.det (2*n+2*t):=by
 rw[Matrix.det_apply']
 apply sumA
 intro σ _
 rw[Fin.prod_univ_four]
 apply At4.weaken ((a40 i x _).mul ((((e _).mul (h _)).mul (u _)).mul (v _)))
 omega
def mat (w:Fin 4→ K) (a:K→ K[X]) :=
  Matrix.of fun j:Fin 4 =>
   ![a (w j),C ((w j)^q)*a (w j),b.β (w j),C ((w j)^q)*b.β (w j)]
theorem ua {z:K} (h:z∈b.W):b.u z=b.A z+b.k.m*b.β z:=by
 rw[b.ue h,b.ae h,b.βe h];rfl
theorem au {z:K} (h:z∈b.W):b.A z=b.u z+b.k.m*b.β z:=by
 rw[b.ua h,add_assoc,CharTwo.add_self_eq_zero,add_zero]
theorem shear (w:Fin 4→ K) (hw:∀j,w j∈b.W) :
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
theorem uD2V (w:Fin 4→ K) (hw:∀j,w j∈b.W)
  (m n:ℕ) (du:∀j,(b.u (w j)).natDegree≤m) (db:∀j,(b.β (w j)).natDegree≤n):
  (b.mat w b.A).det.natDegree≤2*m+2*n:=by
 rw[←b.shear w hw]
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
theorem det_v (w:Fin 4→ K) (hw:∀j,w j∈b.W)
  (dn:(b.mat w b.A).det≠0) {z:K} (hz:z∈b.W) (x:F) (h:0< v4 i x b.T) :
  4*v4 i x (b.row z hz).Δ+18*v4 i x (loc (Twin.ueZ (b.row z hz).D))≤4*v4 i x (b.mat w b.A).det+2*v4 i x b.B:=by
 let tr:=v4 i x (loc (Twin.ueZ (b.row z hz).D))
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ+5*tr-v4 i x b.B+3)/4
 have c (j:Fin 4):At4 i x (b.A (w j)) n:=by
  apply (a4 _ _ _).weaken
  have:=b.uAhR hz (hw j) x h
  unfold n tr
  omega
 have d (j:Fin 4):At4 i x (b.β (w j)) tr:=by
  unfold tr
  by_cases ht:0<v4 i x (loc (Twin.ueZ (b.row z hz).D))
  ·have v:=(b.uACX hz (hw j) x ht).2.2
   have:=(Twin.ukH i x ht).2
   exact (a4 _ _ _).weaken (by omega)
  exact (a40 _ _ _).weaken (by omega)
 have e:=detA (i:=i) x (b.mat w b.A) n tr c
  (fun j=> ((a40 i x (C ((w j)^q))).mul (c j)).weaken (by omega)) d
  (fun j=> ((a40 i x (C ((w j)^q))).mul (d j)).weaken (by omega)) dn
 unfold n tr at e
 omega
end
section
theorem det_clear (w:Fin 4→ K) (hw:∀j,w j∈b.W) (z:K) :
  g.t∣(b.mat w b.A).det*p.FF z∧g.t∣(b.mat w b.A).det*p.dd g z:=by
 let R:=b.mat w b.A
 let V:=![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
 have e (j:Fin 4):g.t∣R j ⬝ᵥ V:=by
  have d:= (b.row _ (hw j)).first.1
  rw[←b.ae (hw j),←b.βe (hw j)] at d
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
private theorem cramer_three53 (A:Matrix (Fin 4) (Fin 4) K[X]) (B:Fin 4→K[X])
  (ℓ:K[X]) (cols:∀i j,ℓ∣A i j) (j:Fin 4):ℓ^3∣A.cramer B j:=by
 rw[Matrix.cramer_apply,Matrix.det_apply']
 apply Finset.dvd_sum
 intro σ _
 apply dvd_mul_of_dvd_right
 let D (c:Fin 4):=if c=j then (1:K[X]) else ℓ
 have d (c:Fin 4):D c∣A.updateCol j B (σ c) c:=by
  by_cases e:c=j
  ·rw[show D c=1 from if_pos e]
   exact one_dvd _
  rw[show D c=ℓ from if_neg e,Matrix.updateCol_ne e]
  exact cols _ _
 have e:D 0*D 1*D 2*D 3=ℓ^3:=by
  unfold D
  fin_cases j<;>norm_num<;>ring
 rw[Fin.prod_univ_four,←e]
 exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (d 0) (d 1)) (d 2)) (d 3)
theorem triple_det51 (w:Fin 4→ K) (hw:∀j,w j∈b.W)
  (dn:(b.mat w b.A).det≠0) {z:K} (hzw:z∈b.W) (x:F)
  (ht:0<v4 i x (loc (Twin.ueZ (b.row z hzw).D))) :
  ∃L:K[X],L≠0∧v4 i x L+3≤v4 i x (b.mat w b.A).det ∧
   g.t∣L*p.FF z∧g.t∣L*p.dd g z:=by
 let R:=b.mat w b.A
 obtain ⟨j,_,xj⟩:=vloc i x ht
 let ℓ:K[X]:=X-C (BinaryIRSProfile.domain j)
 have ln:ℓ≠0:=X_sub_C_ne_zero _
 have lv:0<v4 i x ℓ:=by
  apply (vroot i x ln).mpr
  rw[xj,veval]
  simp[ℓ]
 have lift (P:K[X]) (hp:1≤v4 i x P):ℓ∣P:=by
  by_cases np:P=0
  ·rw[np]; exact dvd_zero _
  have vv:=(vroot i x np).mp (by omega)
  rw[xj,veval] at vv
  apply Polynomial.dvd_iff_isRoot.mpr
  unfold IsRoot
  exact i.injective (by simpa using vv)
 have d0 (k:Fin 4):ℓ∣R k 0:=lift _ (b.uACX hzw (hw k) x ht).2.1
 have d1 (k:Fin 4):ℓ∣R k 1:=dvd_mul_of_dvd_right (d0 k) (C ((w k)^q))
 have d2 (k:Fin 4):ℓ∣R k 2:=lift _ (b.uACX hzw (hw k) x ht).2.2
 have d3 (k:Fin 4):ℓ∣R k 3:=dvd_mul_of_dvd_right (d2 k) (C ((w k)^q))
 have cols (k j:Fin 4):ℓ∣R k j:=by
  fin_cases j
  ·exact d0 k
  ·exact d1 k
  ·exact d2 k
  ·exact d3 k
 have ld1:ℓ^3∣R.det:=by
  rw[Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  rw[Fin.prod_univ_four,show ℓ^3=ℓ*ℓ*ℓ*1 by ring]
  exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (cols _ _) (cols _ _)) (cols _ _)) (one_dvd _)
 obtain ⟨L,hL⟩:=ld1
 have Ln:L≠0:=right_ne_zero_of_mul (show ℓ^3*L≠0 by rw[←hL]; exact dn)
 have vdown:v4 i x L+3≤v4 i x R.det:=by
  rw[hL,vmul i x (pow_ne_zero 3 ln) Ln,vpow i x ln]
  norm_num only [Nat.cast_ofNat]
  omega
 refine ⟨L,Ln,vdown,?_⟩
 let V:=![g.h 0+p.B 0,g.h 1+p.B 1,p.A 0,p.A 1]
 have e (k:Fin 4):g.t∣R k ⬝ᵥ V:=by
  have d:= (b.row _ (hw k)).first.1
  rw[←b.ae (hw k),←b.βe (hw k)] at d
  convert d using 1
  simp[R,V,dotProduct,Fin.sum_univ_four,mat,Parts.FF,Parts.dd,Parts.BB,hz,part,-map_pow]
  ring
 choose B he using e
 have div (k:Fin 4):g.t∣L*V k:=by
  obtain ⟨u,hu⟩:=cramer_three53 R B ℓ cols k
  have eq:=u1r R B V g.t he k
  rw[hL,hu,mul_assoc,mul_left_comm g.t (ℓ^3)] at eq
  exact ⟨u,mul_left_cancel₀ (pow_ne_zero 3 ln) eq⟩
 constructor
 ·convert dvd_add (div 2) (dvd_mul_of_dvd_right (div 3) (C (z^q))) using 1
  simp[V,Parts.FF,part,-map_pow];ring
 ·convert dvd_add (div 0) (dvd_mul_of_dvd_right (div 1) (C (z^q))) using 1
  simp[V,Parts.BB,Parts.dd,hz,part,-map_pow];ring
structure Pen (b:Batch g p i) where
 V:Finset K
 sub:V⊆b.W
 size:40100≤ V.card
 qual:q=1∨q=2
 a0:K[X]
 a1:K[X]
 c0:K[X]
 c1:K[X]
 L:K→ K[X]
 ld:∀z∈V,(L z).natDegree≤54032
 div71:∀z∈V,∀D:K[X],D∣b.u z→D∣b.β z→D∣L z
 common65:∀z∈V,∀w∈V,(L z).natDegree=(L w).natDegree
 ae:∀z∈V,b.A z=L z*(a0+C (z^q)*a1)
 ce:∀z∈V,b.β z=L z*(c0+C (z^q)*c1)
 kind:(a1=0∧c1=0)∨a0*c1+a1*c0≠0
 stable69:∀z∈V,∀w∈V,∀x:F,0<v4 i x Ndom→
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
