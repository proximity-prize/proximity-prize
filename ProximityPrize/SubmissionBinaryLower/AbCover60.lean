import ProximityPrize.SubmissionBinaryLower.GroupOfFourthAbFibre47
set_option Elab.async false

set_option linter.all false

section UnitAbCover60
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
set_option maxRecDepth 6300
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "RatK" => FractionRing BinaryIRSProfile.Field[X]
local notation (priority := high) "X" => Polynomial.X
variable {D:KerD45Data}
attribute [local irreducible] Ndom
set_option maxHeartbeats 1550000
local notation "L₀" => AlgebraicClosure K
local notation "ι₀" => algebraMap K L₀
namespace Twin
variable {S:KerD45Syzygy D} (f:Twin S)
section
variable {F:Type*} [Field F] [CharP F 2] (i:K→+*F) (x:F)
noncomputable def triple49 (D:KerD45Data):=Finset.univ.filter fun j=> 3≤ D.k j
theorem triple_degree49:(loc (triple49 D)).natDegree=D.n3:=by
 unfold triple49 KerD45Data.n3
 exact loc_deg (Finset.univ.filter fun j:I=> 3≤ D.k j)
omit [CharP F 2] in
theorem vtriple49 (h:0< v4 i x (loc (triple49 D))):
  v4 i x Ndom=1∧v4 i x (loc (triple49 D))=1:=by
 have dvd:loc (triple49 D)∣Ndom:=by
  rw[v_univ47]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
 have:=vdvd i x ndomN dvd
 have:=vnode i x
 omega
theorem op_shift49 (y:K):
  op (D.gj 2) f.κ (Ndom*(D.gj 1*(S.R+delta S*C y)^2+
   (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2)) =
    loc (highPlaneSites S)^4*f.E:=by
 rw[←f.oe]
 unfold OpSite
 change _=op _ _ (Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2))
 rw[show Ndom*(D.gj 1*(S.R+delta S*C y)^2+
     (D.gj 2*(C y)^4+D.gj 1*(C y)^2+D.gj 0)*(delta S)^2) =
    Ndom*(D.gj 1*S.R^2+D.gj 0*(delta S)^2)+(f.Δ*C y)^4*(D.gj 2*Ndom) by
      rw[add_pow_char _ _ 2,←f.dd]
      linear_combination Ndom*D.gj 1*(C y)^2*f.Δ^4*CharTwo.two_eq_zero (R:=K[X]),
   op_add,op_mul_flat _ _ _ _ (derivative_fourth _) (hasse2_fourth _),
   op_aM _ _ _ f.mh,mul_zero,add_zero]
include f in
theorem v_shift49 (j:I) (hj:x=i (BinaryIRSProfile.domain j)) (jk:3≤ D.k j):
  At4 i x (S.R+delta S*C (D.y j)) (v4 i x (loc (highPlaneSites S))) ∧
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
  rw[hj,veval,eval_add,eval_mul,eval_C,val]
  simp[delta,CharTwo.add_self_eq_zero]
 have:=vnode i x
 have:=vsplit i x S
 have:=vnn i x (loc (low D))
 have:=vnn i x (loc (off S))
 omega
theorem v_bound49 (h:0< v4 i x (loc (triple49 D))):
  1≤ v4 i x (D.gj 2)∧3≤ v4 i x (D.gj 1) ∧
  2*v4 i x (D.gj 2)-1+min (v4 i x (D.gj 1)+2*v4 i x (loc (highPlaneSites S)))
   (5+2*v4 i x (delta S))≤4*v4 i x (loc (highPlaneSites S))+v4 i x f.E:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 obtain ⟨r,c,b,a⟩:=f.v_shift49 i x j hx (Finset.mem_filter.mp hj).2
 refine ⟨a,b,?_⟩
 let J:=Ndom*(D.gj 1*(S.R+delta S*C (D.y j))^2+
   (D.gj 2*(C (D.y j))^4+D.gj 1*(C (D.y j))^2+D.gj 0)*(delta S)^2)
 have he:op (D.gj 2) f.κ J=loc (highPlaneSites S)^4*f.E:=f.op_shift49 (D.y j)
 have hn:op (D.gj 2) f.κ J ≠0:=by
  rw[he];exact mul_ne_zero (pow_ne_zero _ (loc_nonzero _)) f.en
 have jn:J≠0:=by intro z;simp[z,op] at hn
 have b2:=(a4 i x (D.gj 1)).mul (r.pow 2)
 have c2:=c.mul ((a4 i x (delta S)).pow 2)
 have jv:=((a4 i x Ndom).mul ((b2.weaken (min_le_left _ _)).add (c2.weaken (min_le_right _ _)))) jn
 have ov:=vop i x (D.gj 2) f.κ J hn
 rw[he,vmul i x (pow_ne_zero _ (loc_nonzero _)) f.en,vpow i x (loc_nonzero _)] at ov
 have:=vtriple49 i x h
 unfold J at ov
 norm_num at jv ov
 omega
theorem price_triple49 (p:Cool f) (h:0< v4 i x (loc (triple49 D))):
  3+v4 i x (loc (off S))≤ v4 i x f.E ∧
  (v4 i x f.E=3→v4 i x (delta S)≤4∧3≤ v4 i x p.n):=by
 obtain ⟨av,bv,ov⟩:=f.v_bound49 i x h
 have vn:=(vtriple49 i x h).1
 have l:=vnn i x (loc (low D))
 have o:=vnn i x (loc (off S))
 have g:=vnn i x (loc (highPlaneSites S))
 have hs:=vsplit i x S
 have d:=vnn i x (delta S)
 have ta:=vtri i x (pow_ne_zero 4 p.an)
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en)
  (mul_ne_zero ndomN (pow_ne_zero _ p.bn)) p.a4
 rw[vpow i x p.an,vmul i x (mul_ne_zero (C_ne_zero.mpr f.mn) D.g2_ne_zero) f.en,
   vmul i x (C_ne_zero.mpr f.mn) D.g2_ne_zero,vconst,vmul i x ndomN (pow_ne_zero _ p.bn),vpow i x p.bn] at ta
 norm_num at ta
 constructor
 ·omega
 intro eq
 have bn:D.gj 1≠0:=left_ne_zero_of_mul (show D.gj 1*loc (low D)^2≠0 by
  rw[f.mm];exact mul_ne_zero ndomN f.m0)
 have me:=congrArg (v4 i x) p.meb
 rw[vmul i x (mul_ne_zero (mul_ne_zero ndomN f.en) bn) (pow_ne_zero _ (loc_nonzero _)),
   vmul i x (mul_ne_zero ndomN f.en) bn,vmul i x ndomN f.en,vpow i x (loc_nonzero _),
   vpow i x (mul_ne_zero ndomN p.nn),vmul i x ndomN p.nn] at me
 have qe:=congrArg (v4 i x) p.qh
 rw[Q,vmul i x (mul_ne_zero f.qn (loc_nonzero _)) f.en,vmul i x f.qn (loc_nonzero _),
    vmul i x p.nn (pow_ne_zero _ p.an),vpow i x p.an] at qe
 have dv:=vdvd i x f.qn (show f.Δ∣f.q from ⟨_,f.qd⟩)
 have de:=f.vΔ i x
 norm_num at me qe
 omega
end
section
open Family47
variable {F:Type*} [Field F] [CharP F 2] (i:K →+* F) (x:F)
omit [CharP F 2] in
theorem low_zero52 (h:0< v4 i x (loc (triple49 D))):v4 i x (loc (low D))=0:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 have:=vnn i x (loc (low D))
 by_contra! ne
 obtain ⟨w,hw,hwx⟩:=vloc i x (show 0< v4 i x (loc (low D)) by omega)
 have eq:w=j:=BinaryIRSProfile.domain.injective (i.injective (hwx.symm.trans hx))
 subst w
 exact (not_lt.mpr (le_trans (by decide:(2:ℕ)≤3) (Finset.mem_filter.mp hj).2))
  (Finset.mem_filter.mp hw).2
include f in
theorem triple_q52 (h:0< v4 i x (loc (triple49 D))):
  v4 i x f.Δ+1≤v4 i x f.q:=by
 obtain ⟨j,hj,hx⟩:=vloc i x h
 have hk:3≤D.k j:=(Finset.mem_filter.mp hj).2
 obtain ⟨av,bv,_⟩:=f.v_bound49 i x h
 let π:=X-C (BinaryIRSProfile.domain j)
 have pn:π≠0:=X_sub_C_ne_zero _
 have pv:0<v4 i x π:=by
  apply (vroot i x pn).mpr
  rw[hx,veval];simp[π]
 have dv:π^2∣Mi D 1+(D.gj 1*C (D.y j)).derivative:=
  (jet_at47 D j (by omega) (C (D.y j)) (by simp)).2.1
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
  have h1:=syzygy_derivative S 1
  have h2:=syzygy_derivative S 2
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
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
section
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
open Polynomial B6401KerDOrders B6401Params B6401ContactKerD B6407Table4Common B6407Table4Common.KerD45Data
open B6407MixedRegular B6407ExteriorNative B6407ExteriorHasse B6407P0Resultant B6407ScaledShearPullback
open B6407HomogeneousShear (reduced_coprime)
open B6407Table4Common.KerD45Syzygy B6407HasseEliminant B6407TerminalResultant B6407P0Profile
open B6407ProfileTowerMinors
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2400000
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
theorem cramer_triple60 (M:Matrix (Fin 4) (Fin 4) K[X]) (k:Fin 4 → K[X])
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
theorem det_triple60 (s:f.Span47) (pr:s.Prim) {d:K[X]} (de:d∣s.D) (du:∀ i,d∣s.u i)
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
  obtain ⟨x,xe⟩:=cramer_triple60 M k d B T d0 d1 a0 a1 b2 b3 t3 j
  have eq:=cramer_value M k s.localV s.D sol j
  rw[me,xe] at eq
  refine ⟨x,?_⟩
  apply mul_left_cancel₀ n
  linear_combination eq
 have v:s.D*d∣E:=by
  apply s.clear_denom_times pr de du
  ·intro j;fin_cases j
   ·simpa [localV] using div 2
   ·simpa [localV] using div 3
  ·intro j;fin_cases j
   ·exact div 0
   ·exact div 1
 rw[me,mul_comm (s.D*d)]
 exact mul_dvd_mul_left _ v
namespace Square
open B6407NativeLabelAssembly
variable {r:f.Rich} {g:s.Square} {p:Parts (s:=s) r}
theorem AbRow.triple_dvd60 {z:K} (y:AbRow g p z):
 loc (Twin.triple49 y.D)∣f.a z∧loc (Twin.triple49 y.D)^2∣f.b z:=by
 let i:=algebraMap K (AlgebraicClosure K)
 have u (x:AlgebraicClosure K):
  v4 i x (loc (Twin.triple49 y.D))≤v4 i x (f.a z) ∧
  v4 i x (loc (Twin.triple49 y.D)^2)≤v4 i x (f.b z):=by
  rw[vpow i x (loc_nonzero _)]
  by_cases h:0<v4 i x (loc (Twin.triple49 y.D))
  ·obtain ⟨a,b,_⟩:=y.w.v_bound49 i x h
   rw[←y.b,vmul i x f.hn y.b_ne] at b
   rw[←y.a] at a
   have l:=congrArg (v4 i x) r.hl
   rw[vmul i x f.hn (AbRow.low (r:=r))] at l
   have:=vnn i x r.l
   have:=Twin.vtriple49 i x h
   omega
  have:=vnn i x (f.a z)
  have:=vnn i x (f.b z)
  omega
 exact ⟨at4_dvd47 i (loc_nonzero _) (fun x _=>(u x).1),
  at4_dvd47 i (pow_ne_zero _ (loc_nonzero _)) (fun x _=>(u x).2)⟩
end Square
end Span47
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitAbCover60
