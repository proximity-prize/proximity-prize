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

section UnitGroupOfFourthAbCoeffs47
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
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
section
end
section
def Square.DetCovered {s:f.Span47} (g:s.Square) (U:Finset K):Prop :=
 ∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z) →
  ∀ B P:K[X],(∀z∈U,B∣f.b z) → (∀z∈U,P∣f.a z∧P^2∣f.b z) → g.t^2*(B*P^2)∣M.det
theorem primitiveSquare (hard:f.Hard) (ab:f.AbHard47) (hq:q=1∨q=2) (hs:10000000000≤ S.card)
  (flat:∀i,s.T i=0) :
  (∃U:Finset K,∃sub:U⊆S,500000000≤ U.card∧(f.restrict sub).Dependent) ∨
  ∃s':f.Span47,∃g:s'.Square,∃U⊆S,9000000000≤ U.card∧g.DetCovered U:=by
 obtain ⟨r,rf,rp⟩:=s.primitive flat
 obtain ⟨d,k,dn,eq,du⟩:=r.flat_factor rf
 have de:d∣r.D:=⟨_,eq⟩
 obtain ⟨U,sub,large,da⟩:=r.clean_rows rp hq dn de du
 by_cases e:(f.restrict sub).Dependent
 ·have:=(natDegree_le_of_dvd de r.dn).trans r.dd
  exact Or.inl ⟨U,sub,by omega,e⟩
 right
 obtain ⟨A,an,rows⟩:=(f.restrict sub).select_rows e
 have full (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z:=by
  obtain ⟨z,hz,g⟩:=rows i
  exact ⟨z,sub hz,g,da z hz⟩
 have dv:=r.det_cover rp de du A full
 have bd:=r.det_bounds A an (fun i => by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) dv
 let t:f.Span47 :=
  ⟨r.D*d,mul_ne_zero r.dn dn,bd.1,fun i => d*r.U i,fun i => d*r.V i,
   fun i => d*r.u i,fun i => d*r.v i,bd.2.1,bd.2.2.1,bd.2.2.2.1,bd.2.2.2.2,
   fun i => by rw[r.ui];ring,fun i => by rw[r.vi];ring⟩
 have td:t.D=(d*k)^2:=by change r.D*d=_;rw[eq];ring
 have tf (i:Fin 2):t.T i=0:=by
  change (r.D*d*(d*r.u i)).derivative=0
  have h:(r.D*r.u i).derivative=0:=rf i
  rw[show r.D*d*(d*r.u i)=d^2*(r.D*r.u i) by ring,derivative_mul,
     derivative_square,h,zero_mul,mul_zero,zero_add]
 have full2 (i:Fin 4):∃z∈S,A i=f.row z∧d∣f.a z∧f.roots52^2∣f.b z∧(1:K[X])∣f.a z:=by
  obtain ⟨z,hz,e,u⟩:=full i
  exact ⟨z,hz,e,u,(f.rootRows52 _ hz).2.1,one_dvd _⟩
 have strong:=r.det_extra rp de du A (f.roots52^2) 1 full2 (isCoprime_one_right)
 rw[one_pow,mul_one] at strong
 have rn:=ne_zero_of_dvd_ne_zero an strong
 have hi:=natDegree_le_of_dvd strong an
 rw[natDegree_mul (left_ne_zero_of_mul rn) (right_ne_zero_of_mul rn),natDegree_pow] at hi
 have mass:=t.mass60 hard (.inr ab) A an (fun i=>by
  obtain ⟨z,hz,g,_⟩:=full i
  exact ⟨z,hz,g⟩) hi
 obtain ⟨g⟩:=t.square_of_flat mass (d*k) td tf
 have deg:=(natDegree_le_of_dvd de r.dn).trans r.dd
 refine ⟨t,g,U,sub,by omega,?_⟩
 intro M hm B P b p
 rw[←g.dn]
 refine r.det_triple60 rp de du M B P ?_
 intro i
 obtain ⟨z,hz,h⟩:=hm i
 exact ⟨z,sub hz,h,da z hz,b z hz,p z hz⟩
end
section
variable {F:Type*} [Field F] [CharP F 2]
theorem Param47.select_v4roots {u:K→ K[X]} {i:ℕ} {T:Finset K} (ι:K →+* F) (hu:Param47 S i u) (sub:T⊆S) (ne:T.Nonempty)
  (n:∀z∈T,u z≠0) (p:K[X]) :
  ∃ U⊆T,T.card≤ U.card+p.natDegree*i∧∀z∈U,∀w∈U,∀x∈(p.map ι).roots.toFinset,
   rootMultiplicity x ((u z).map ι)=rootMultiplicity x ((u w).map ι):=by
 have roots47_count (p:K[X]):(p.map ι).roots.toFinset.card≤ p.natDegree:=by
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
  exact b.trans (Nat.mul_le_mul_right _ (roots47_count p))
 have eq (w:K) (hw:w∈T\A) (x:F) (hx:x∈(p.map ι).roots.toFinset):d x w=d x (h x):=by
  obtain ⟨hw,hn⟩:=Finset.mem_sdiff.mp hw
  exact le_antisymm (le_of_not_gt (fun t => hn (Finset.mem_biUnion.mpr
   ⟨x,hx,Finset.mem_filter.mpr ⟨hw,t⟩⟩))) (hmin x w hw)
 exact ⟨T\A,Finset.sdiff_subset,Finset.card_le_card_sdiff_add_card.trans
  (Nat.add_le_add_left cap _),fun z hz w hw x hx => (eq z hz x hx).trans (eq w hw x hx).symm⟩
/-- Outside the roots of one nonzero coefficient, all members of the
family have the largest degree attained on the original set. -/
theorem Param47.degree68 {u:K→K[X]} {n:ℕ} {U:Finset K}
 (hu:Param47 S n u) (sub:U⊆S) (ne:U.Nonempty) (nz:∀z∈U,u z≠0):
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
theorem selectOrders47 (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z))
  (bn:∀z∈S,f.b z≠0) (qn:∀z∈S,(f.a z*(f.H*f.b z)).derivative≠0)
  {U:Finset K} (sub:U⊆S) (hs:9000000000≤ U.card)
  (i:K→+*F) (A:K[X]) (ad:A.natDegree≤5000000) :
  ∃W⊆U,3000000252≤ W.card∧∀z∈W,∀w∈W,∀x:F,0< v4 i x A →
   v4 i x (f.a z)=v4 i x (f.a w)∧v4 i x (f.b z)=v4 i x (f.b w) ∧
   v4 i x ((f.a z*(f.H*f.b z)).derivative)=v4 i x ((f.a w*(f.H*f.b w)).derivative):=by
 obtain ⟨V,vu,vc,va⟩:=pa.select_v4roots i sub (Finset.card_pos.mp (by omega))
   (fun z hz => f.an z (sub hz)) A
 have vs:=vu.trans sub
 obtain ⟨T,tv,tc,tb⟩:=pb.select_v4roots i vs (Finset.card_pos.mp (by omega))
   (fun z hz => mul_ne_zero f.hn (bn z (vs hz))) A
 have ts:=tv.trans vs
 obtain ⟨W,wt,wc,wq⟩:=(pa.mul pb).deriv.select_v4roots i ts (Finset.card_pos.mp (by omega))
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
end Span47
end
end Family47
end
section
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
section
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] (i:K →+* F)
theorem vmax47 (x:F) (a:K[X]) (an:a≠0):v4 i x a≤ a.natDegree:=by
 have b:=natDegree_le_of_dvd (pow_rootMultiplicity_dvd (a.map i) x) (mapN i an)
 rw[natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_map] at b
 exact Int.ofNat_le.mpr b
theorem finite_common47 (W:Finset K) (sub:W⊆S) (hs:85≤ W.card)
  (pb:Param47 S 84 (fun z=>f.H*f.b z)) (bn:∀z∈S,f.b z≠0)
  (T:K[X]) (tn:T≠0)
  (same:∀z∈W,∀w∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)=v4 i x (f.b w)) :
  ∃ B:K[X],B≠0∧(∀z∈S,B∣f.b z) ∧
   ∀z∈W,∀x:F,0< v4 i x T → v4 i x (f.b z)≤ v4 i x B:=by
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0< W.card by omega)
 let B:=EuclideanDomain.gcd (f.b y) (T^357229)
 have byn:=bn y (sub hy)
 have n:B≠0:=fun h=> byn (EuclideanDomain.gcd_eq_zero_iff.mp h).1
 have dv:B∣f.b y:=EuclideanDomain.gcd_dvd_left _ _
 have dc:∀z∈W,B∣f.b z:=by
  intro z hz
  apply at4_dvd47 i n
  intro x _
  by_cases h:0< v4 i x T
  ·rw[same z hz y hy x h]
   exact vdvd i x byn dv
  have d:B∣T^357229:=EuclideanDomain.gcd_dvd_right _ _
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
  rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (f.b y) (T^357229)]
  exact (((a4 i x _).mul (a40 i x _)).weaken (by omega)).add
   ((((a4 i x T).pow 357229).mul (a40 i x _)).weaken (by omega))
 exact g n
end
section
private theorem ab_det49 {d:K[X]} (A:Matrix (Fin 4) (Fin 4) K[X])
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
 have ll:L≤85234:=(data _ (hz 0)).acaps.2.1
 let B:Fin 4 → K[X]:=fun i => f.c (z i)
 let W:Fin 4 → ℕ := ![κ-L,κ-L,κ,κ]
 have hn:=congrArg natDegree r.hl
 rw[natDegree_mul f.hn AbRow.low,locator_degree] at hn
 have n:f.H.natDegree+L=2097152:=hn
 have bands (i:Fin 4):(f.a (z i)).natDegree+L≤κ ∧
   (f.b (z i)).natDegree≤κ∧(B i).natDegree+L≤(4194300+κ):=by
  let y:=data (z i) (hz i)
  have pr:cost y.D+r.l.natDegree=κ:=st _ (hz i)
  have sh:=y.w.cap.short
  rw[←y.lh] at sh
  have v:=(y.w.guard47 y.unpaid).2.2.2.2.1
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
  have g:=cramer_value A B s.mainV s.D m j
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
theorem trimCaps47 (data:∀z∈S,AbRow g p z) (κ:ℕ) (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ) (U:Finset K) (sub:U⊆S) (hs:9000000000≤ U.card)
  (det:g.DetCovered U) (nf:¬(f.restrict sub).Dependent)
  (B:K[X]) (bn:B≠0) (bd:∀M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈U,M i=f.row z) → g.t^2*B∣M.det) :
  2*(g.t.natDegree+r.l.natDegree)+B.natDegree≤4*κ∧B.natDegree≤380340 ∧
  (∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤(4194300+4*κ)) ∧
  ∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree≤(2097148+4*κ):=by
 obtain ⟨A,an,row⟩:=(f.restrict sub).select_rows nf
 have full:∀i,∃z∈U,A i=f.row z:=by
  intro i;obtain ⟨z,h,e⟩:=row i;exact ⟨z,h,e⟩
 have d:=bd A full
 rw[←g.dn] at d
 obtain ⟨dv,du,db⟩:=ab_det49 g p _ an (fun j=>by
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
   exact wz_ne47 (g:=g) z (sub hz) (by simp[wz,part,h])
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
  rw[natDegree_mul f.hn AbRow.low,locator_degree] at hn
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (show 0< U.card by omega)
  have wt:=(data z (sub hz)).w.weight50
  have ki:=st z (sub hz)
  have sh:=(data z (sub hz)).w.width63
  have v3:=((data z (sub hz)).w.guard47 (data z (sub hz)).unpaid).2.2.2.2.1
  rw[←(data z (sub hz)).lh] at wt sh
  have exact_cap:κ≤357229:=by omega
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
theorem adegree48 (i:Fin 2) (an:p.A i≠0) :
  2*2097152+4*(p.A i).natDegree+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+(4194300+4*κ):=by
 have E:=g.wp r i
 rw[p.eq,show Ndom^3*(p.A i^4+Ndom*p.B i^4)=
   (Ndom^2*Ndom)*p.A i^4+(Ndom*p.B i)^4 by ring] at E
 have e:=congrArg derivative E
 rw[derivative_add,derivative_fourth,add_zero,derivative_mul,derivative_fourth,mul_zero,
  add_zero,derivative_mul,derivative_square,zero_mul,zero_add,derivative_add,
  derivative_fourth,zero_add,locator_structure.1] at e
 have n:=C_ne_zero.mpr locator_structure.2.1
 have d:=congrArg natDegree e
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ ndomN) n) (pow_ne_zero _ an),
  natDegree_mul (pow_ne_zero _ ndomN) n,natDegree_pow,natDegree_pow,
  natDegree_C,locator_degree] at d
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
theorem bdegree48 (i:Fin 2) (bn:p.B i≠0) :
  4*(p.B i).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have wd:(r.l*s.W i).natDegree≤721516:=by
  have:=g.W60 r i
  exact natDegree_mul_le.trans (by omega)
 have h:=ab_small _ _ _ (p.eq i) wd bn
 have e:=p.adegree48 g B κ bn0 db i h.1
 omega
theorem bz48 {z:K} (y:AbRow g p z) :
  4*(p.BB z).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
 have emin:2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_contra! h
  have e (i:Fin 2):p.B i=0:=by
   by_contra n
   have:=p.bdegree48 g B κ bn0 db i n
   omega
  apply y.bb
  simp[BB,part,e]
 have bd (i:Fin 2):4*(p.B i).natDegree+2097156+B.natDegree≤2*(g.t.natDegree+r.l.natDegree)+4*κ:=by
  by_cases v:p.B i=0
  ·rw[v,natDegree_zero];exact emin
  ·exact p.bdegree48 g B κ bn0 db i v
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
 bc:B.natDegree≤380340
 vd:∀ i,(B*s.V i).natDegree+2*r.l.natDegree≤4194300+4*κ
 ud:∀z:K,2*(g.nz z).natDegree+B.natDegree+2*r.l.natDegree≤2097148+4*κ
 extra60:∀z,∀hz:z∈W,∀x:F,0<v4 i x T →
  v4 i x (f.b z)+2*v4 i x (loc (Twin.triple49 (row z hz).D))≤v4 i x B
 det60:∀ M:Matrix (Fin 4) (Fin 4) K[X],(∀i,∃z∈W,M i=f.row z) → g.t^2*B∣M.det
 stable68:∀z∈W,∀w∈W,(f.b z).natDegree=(f.b w).natDegree∧
   (f.a z*(f.H*f.b z)).derivative.natDegree=(f.a w*(f.H*f.b w)).derivative.natDegree
include g p in
theorem batch47 (U:Finset K) (sub:U⊆S) (hs:9000000000≤ U.card)
  (det:g.DetCovered U) (nf:¬(f.restrict sub).Dependent)
  (pa:Param47 S 84 f.a) (pb:Param47 S 84 (fun z=>f.H*f.b z))
  (data:∀z∈S,AbRow g p z) (κ:ℕ)
  (st:∀z,∀h:z∈S,cost (data z h).D+r.l.natDegree=κ)
  (ord:∀z,∀h:z∈S,∀w,∀hw:w∈S,(data z h).D.k=(data w hw).D.k):Nonempty (Batch g p i):=by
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
 obtain ⟨U₀,s₀,c₀,e₀⟩:=selectOrders47 pa pb bn qn sub hs i T td
 obtain ⟨U₁,s₁,c₁,e₁⟩:=pb.degree68 (s₀.trans sub) (Finset.card_pos.mp (by omega))
   (fun z hz=>mul_ne_zero f.hn (bn z (sub (s₀ hz))))
 obtain ⟨W,s₂,c₂,e₂⟩:=(pa.mul pb).deriv.degree68 (s₁.trans (s₀.trans sub))
   (Finset.card_pos.mp (by omega)) (fun z hz=>qn z (sub (s₀ (s₁ hz))))
 have sw:=s₂.trans (s₁.trans s₀)
 have e:=fun z (hz:z∈W) w (hw:w∈W)=>e₀ z (s₁ (s₂ hz)) w (s₁ (s₂ hw))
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
 refine ⟨⟨W,by omega,fun z hz=>data z (ws hz),k,y,hy,T,rfl,?_,?_,B*P^2,bp,?_,κ,fun z hz w hw=>ord z (ws hz) w (ws hw),fun z hz=>st z (ws hz),cap,bc,vd,ud,?_,?_,?_⟩⟩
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
 ·intro z hz w hw
  have d:(f.H*f.b z).natDegree=(f.H*f.b w).natDegree:=e₁ z (s₂ hz) w (s₂ hw)
  rw[natDegree_mul f.hn (bn _ (ws hz)),natDegree_mul f.hn (bn _ (ws hw))] at d
  exact ⟨Nat.add_left_cancel d,e₂ z hz w hw⟩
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
theorem udg {z:K} (h:z∈b.W):(b.u z).natDegree≤116816:=by
 rw[b.ue h];exact ((b.row z h).bcaps b.k).1
theorem βdg {z:K} (h:z∈b.W):(b.β z).natDegree≤116816:=by
 rw[b.βe h];exact ((b.row z h).bcaps b.k).2.1
theorem βn {z:K} (h:z∈b.W):b.β z≠0:=by rw[b.βe h];exact (b.row z h).bn
theorem mn {z:K} (h:z∈b.W):b.m z≠0:=by rw[b.me h];exact (b.row z h).mn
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
 have wt:=v.w.weight50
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
  unfold FourthRow47 at un
  have dcap:(B6407ScaledShearPullback.denominator (v.D.gj 2)).natDegree≤cost v.D:=by
   have g:=Twin.deggcd47 _ v.D.g2_ne_zero;have a:=(degABC v.D).1;omega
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
 ·have u:=(v.joint60 b.k).2
  omega
end Batch
end
namespace Batch
variable {F:Type*} [Field F] [CharP F 2] [IsAlgClosed F] {i:K →+* F}
variable {g:s.Square} {p:Parts (s:=s) r} (b:Batch g p i)
section
theorem inside52 {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
  (ht:0< v4 i x b.T) :
  2*v4 i x (b.row z hz).Δ+5*v4 i x (loc (Twin.triple49 (b.row z hz).D))≤4*v4 i x (b.A w)+v4 i x b.B:=by
 let y:=b.row z hz
 have h0:=(b.row w hw).vqa i x
 rw[←b.ae hw] at h0
 have d:=vdvd i x y.qn y.qd
 have rr:=(b.same z hz w hw x ht).2
 rw[←y.qeq,vpow i x y.qn] at rr
 have u:=vnn i x r.l
 have v:=vnn i x (b.row w hw).E
 have e:=b.bv w hw x ht
 change 2*v4 i x y.Δ+5*v4 i x (loc (Twin.triple49 y.D))≤_
 have q:v4 i x y.Δ+v4 i x (loc (Twin.triple49 y.D))≤v4 i x y.Q:=by
  by_cases h:0<v4 i x (loc (Twin.triple49 y.D))
  ·rw[(Twin.vtriple49 i x h).2]
   exact y.w.triple_q52 i x h
  omega
 by_cases tr:0<v4 i x (loc (Twin.triple49 y.D))
 ·have same:Twin.triple49 y.D=Twin.triple49 (b.row w hw).D:=by
   unfold Twin.triple49
   rw[show y.D.k=(b.row w hw).D.k from b.orders z hz w hw]
  have trw:=tr
  rw[same] at trw
  have lim:=((b.row w hw).w.price_triple49 i x (b.row w hw).c trw).1
  have o:=vnn i x (loc (off (b.row w hw).σ))
  have eq:=(Twin.vtriple49 i x tr).2
  change _≤v4 i x (b.row w hw).E at lim
  omega
 omega
theorem inside {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
  (ht:0< v4 i x b.T) :
  2*v4 i x (b.row z hz).Δ≤4*v4 i x (b.A w)+v4 i x b.B:=by
 have:=b.inside52 hz hw x ht
 have:=vnn i x (loc (Twin.triple49 (b.row z hz).D))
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
theorem triple_score50 {z:K} (hz:z∈b.W) (x:F) :
  let T:=v4 i x (loc (Twin.triple49 (b.row z hz).D))
  T≤ v4 i x Ndom∧3*T≤ v4 i x (b.row z hz).E:=by
 let y:=b.row z hz
 change v4 i x (loc (Twin.triple49 y.D))≤_∧3*v4 i x (loc (Twin.triple49 y.D))≤ v4 i x y.w.E
 by_cases h:0< v4 i x (loc (Twin.triple49 y.D))
 ·have:=Twin.vtriple49 i x h
  have:=y.w.price_triple49 i x y.c h
  have:=vnn i x (loc (off y.σ))
  omega
 have:=vnn i x Ndom
 have:=vnn i x y.w.E
 omega
theorem triple_b52 {z:K} (hz:z∈b.W) (x:F) (h:0<v4 i x b.T)
  (trp:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))) :
  2≤v4 i x (f.b z)∧(v4 i x (b.row z hz).E=3 → 3≤v4 i x (f.b z)):=by
 let y:=b.row z hz
 have gj:=(y.w.v_bound49 i x trp).2.1
 rw[←y.b,vmul i x f.hn y.b_ne] at gj
 have l:=Twin.low_zero52 i x trp
 rw[←y.lh] at l
 have hl:=congrArg (v4 i x) r.hl
 rw[vmul i x f.hn (AbRow.low (r:=r))] at hl
 have:=Twin.vtriple49 i x trp
 have:=b.bv z hz x h
 refine ⟨by omega,?_⟩
 intro em
 have m:=((y.w.price_triple49 i x y.c trp).2 em).2
 have:=y.vmn i x
 have:=y.vmb i x
 change v4 i x y.E=3 at em
 omega
theorem triple_row53 {z w:K} (hz:z∈b.W) (hw:w∈b.W) (x:F)
  (ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))) :
  3≤v4 i x (b.row w hw).E∧1≤v4 i x (b.A w)∧1≤v4 i x (b.β w):=by
 have same:Twin.triple49 (b.row z hz).D=Twin.triple49 (b.row w hw).D:=by
  unfold Twin.triple49
  rw[b.orders z hz w hw]
 rw[same] at ht
 have pw:3≤v4 i x (b.row w hw).E:=by
  have:=b.triple_score50 hw x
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
  (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero) y.w.en)
  (mul_ne_zero ndomN (pow_ne_zero _ y.bn)) y.c.a4
 rw[vpow i x y.an,vmul i x (mul_ne_zero (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero) y.w.en,
   vmul i x (C_ne_zero.mpr y.w.mn) y.D.g2_ne_zero,vconst,vmul i x ndomN (pow_ne_zero _ y.bn),vpow i x y.bn] at va
 have:=vnn i x (y.D.gj 2)
 have:=vnn i x Ndom
 change 3≤v4 i x y.w.E at pw
 change 0+v4 i x y.w.E-1≤_ at vb
 norm_num at va vb
 omega
end
end Batch
end Square
end Span47
end
end Family47
end
section
set_option maxHeartbeats 1550000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace Span47
variable {f} (s:f.Span47)
namespace Mob47
section
def point (q:ℕ) (u β:K→ K[X]) (z:K):Fin 4 → K[X] :=
 ![u z,C (z^q)*u z,β z,C (z^q)*β z]
theorem unit_diff (hq:q=1∨q=2) {y z:K} (ne:y≠z):IsUnit (C (y^q)-C (z^q)):=by
 have sq:(C (y^q)-C (z^q))^2=zc47 q y-zc47 q z:=by
  rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,sub_eq_add_neg,CharTwo.neg_eq]
  rfl
 have h:=zc47_unit hq ne
 rw[←sq,pow_two] at h
 exact isUnit_of_mul_isUnit_left h
private theorem update_eq (A:Matrix (Fin 4) (Fin 4) K[X]) (i:Fin 4) (r:Fin 4 → K[X]) :
  (A.updateRow i r).det=(A.transpose.adjugate i) ⬝ᵥ r:=by
 rw[←cramer_transpose_apply,cramer_eq_adjugate_mulVec]
 rfl
theorem adj_bound (A:Matrix (Fin 4) (Fin 4) K[X]) (i j:Fin 4)
  (ad:∀ l k,(A l k).natDegree≤116816) :
  (A.transpose.adjugate i j).natDegree≤467264:=by
 let row:Fin 4 → K[X]:=fun k => if j=k then 1 else 0
 have u:=update_eq A i row
 have w:A.transpose.adjugate i ⬝ᵥ row=A.transpose.adjugate i j:=by
  simp[dotProduct,row]
 rw[w] at u
 rw[←u]
 apply (det_degree _ (fun _=>116816) ?_).trans (by decide)
 intro k l
 by_cases e:k=i
 ·subst k
  rw[Matrix.updateRow_self]
  unfold row
  split<;>simp
 rw[Matrix.updateRow_ne e]
 exact ad _ _
def Kernel (q:ℕ) (S:Finset K) (u β:K→ K[X]):Prop :=
 ∃a b c d:K[X],(a≠0∨b≠0∨c≠0∨d≠0)∧(a*d+b*c).natDegree≤934528 ∧
  ∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)
private theorem update {u β:K→ K[X]} (no:¬Kernel q S u β)
  (A:Matrix (Fin 4) (Fin 4) K[X]) (an:A.det≠0) (i:Fin 4)
  (ad:∀ l k,(A l k).natDegree≤116816) :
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
theorem kernel47 {u β:K→ K[X]} (ud:∀z∈S,(u z).natDegree≤116816)
  (bd:∀z∈S,(β z).natDegree≤116816)
  (det:∀ w:Fin 4→ K,(∀i,w i∈S) → (Matrix.of fun i:Fin 4 => point q u β (w i)).det=0) :
  Kernel q S u β:=by
 by_contra no
 have get (m:ℕ) (hm:m≤4) :
   ∃ (A:Matrix (Fin 4) (Fin 4) K[X]),A.det≠0 ∧
    (∀ l k,(A l k).natDegree≤116816)∧∀ i:Fin 4,i.val< m → ∃ z∈S,A i=point q u β z:=by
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
  (hq:q=1∨q=2) (hs:2000000000≤ S.card) (bn:∀z∈S,β z≠0)
  (n:a≠0∨b≠0∨c≠0∨d≠0) (zero:a*d+b*c=0)
  (eq:∀z∈S,u z*(c+C (z^q)*d)=β z*(a+C (z^q)*b)) :
  ∃V⊆S,1100000000≤ V.card∧∃A D:K[X],IsCoprime A D ∧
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
  (bn:β≠0) (gd:∀e:K[X],e∣u → e∣β → e.natDegree≤45605) :
  ∃m:K[X],m.natDegree≤45605∧u=m*a∧β=m*b:=by
 have x:b∣β:=cp.symm.dvd_of_dvd_mul_right ⟨u,by rw[mul_comm b,eq]⟩
 obtain ⟨m,e⟩:=x
 have b0:b≠0:=by intro n;exact bn (by rw[e,n,zero_mul])
 have ua:u=m*a:=by
  apply mul_right_cancel₀ b0
  rw[eq,e];ring
 have ba:β=m*b:=e.trans (mul_comm _ _)
 exact ⟨m,gd m ⟨a,ua⟩ ⟨b,ba⟩,ua,ba⟩
end Mob47
theorem mobius_ab47 (hq:q=1∨q=2) {U:Finset K} (hs:2000000000≤ U.card)
  (u β:K→ K[X]) (bn:∀z∈U,β z≠0) (ud:∀z∈U,(u z).natDegree≤116816)
  (bd:∀z∈U,(β z).natDegree≤116816)
  (gd:∀z∈U,∀e:K[X],e∣u z → e∣β z → e.natDegree≤45605)
  (det:∀ w:Fin 4→ K,(∀i,w i∈U) → (Matrix.of fun i:Fin 4 =>
   ![u (w i),C ((w i)^q)*u (w i),β (w i),C ((w i)^q)*β (w i)]).det=0) :
  ∃ V⊆U,1100000000≤ V.card∧∃ a b c d:K[X],∃m:K→ K[X],
   (∀z∈V,(m z).natDegree≤45605∧u z=m z*(a+C (z^q)*b)∧β z=m z*(c+C (z^q)*d)) ∧
   ((b=0∧d=0)∨a*d+b*c≠0):=by
 obtain ⟨a,b,c,d,ne,cap,e⟩:=Mob47.kernel47 (q:=q) ud bd det
 by_cases zero:a*d+b*c=0
 ·obtain ⟨V,vu,size,A,D,cp,eq⟩:=Mob47.project hq hs bn ne zero e
  have pt (z:K) (hz:z∈V):=Mob47.scalar cp (eq z hz) (bn z (vu hz)) (gd z (vu hz))
  choose! m md ma mb using pt
  refine ⟨V,vu,size,A,0,D,0,m,?_,Or.inl ⟨rfl,rfl⟩⟩
  intro z hz
  simp only[mul_zero,add_zero]
  exact ⟨md z hz,ma z hz,mb z hz⟩
 have good:Mob47.Good q U u β (a*d+b*c).natDegree:=⟨a,b,c,d,zero,rfl,e⟩
 obtain ⟨a0,b0,c0,d0,n0,dd,pr,ee⟩:=Mob47.primitive good
 obtain ⟨V,vu,size,cp⟩:=Mob47.generic hq U n0 pr
 have pt (z:K) (hz:z∈V) :=
  Mob47.scalar (cp z hz) (ee z (vu hz)) (bn z (vu hz)) (gd z (vu hz))
 choose! m md ma mb using pt
 exact ⟨V,vu,by omega,a0,b0,c0,d0,m,fun z hz => ⟨md z hz,ma z hz,mb z hz⟩,Or.inr n0⟩
end Span47
end
end Family47
end
section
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
theorem det_max54 (w:Fin 4→ K) (hw:∀j,w j∈b.W)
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
  4*v4 i x (b.row z hz).Δ+18*v4 i x (loc (Twin.triple49 (b.row z hz).D))≤4*v4 i x (b.mat w b.A).det+2*v4 i x b.B:=by
 let tr:=v4 i x (loc (Twin.triple49 (b.row z hz).D))
 let n:ℤ:=(2*v4 i x (b.row z hz).Δ+5*tr-v4 i x b.B+3)/4
 have c (j:Fin 4):At4 i x (b.A (w j)) n:=by
  apply (a4 _ _ _).weaken
  have:=b.inside52 hz (hw j) x h
  unfold n tr
  omega
 have d (j:Fin 4):At4 i x (b.β (w j)) tr:=by
  unfold tr
  by_cases ht:0<v4 i x (loc (Twin.triple49 (b.row z hz).D))
  ·have v:=(b.triple_row53 hz (hw j) x ht).2.2
   have:=(Twin.vtriple49 i x ht).2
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
 have div (j:Fin 4):g.t∣R.det*V j:=⟨_,cramer_value R B V g.t he j⟩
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
  (ht:0<v4 i x (loc (Twin.triple49 (b.row z hzw).D))) :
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
 have d0 (k:Fin 4):ℓ∣R k 0:=lift _ (b.triple_row53 hzw (hw k) x ht).2.1
 have d1 (k:Fin 4):ℓ∣R k 1:=dvd_mul_of_dvd_right (d0 k) (C ((w k)^q))
 have d2 (k:Fin 4):ℓ∣R k 2:=lift _ (b.triple_row53 hzw (hw k) x ht).2.2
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
  have eq:=cramer_value R B V g.t he k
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
 size:23900≤ V.card
 qual:q=1∨q=2
 a0:K[X]
 a1:K[X]
 c0:K[X]
 c1:K[X]
 L:K→ K[X]
 ld:∀z∈V,(L z).natDegree≤45605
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
end Span47
end
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthAbCoeffs47

section UnitLinFixed60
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
section
set_option maxHeartbeats 850000
namespace Family47
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
theorem normLinear (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear):
  ∃ U⊆S,S.card≤ U.card+30000000∧∃ A B0 B1 C0 C1 C2 C3:K[X],
   A≠0∧A.natDegree≤357229∧B0.natDegree≤357229∧B1.natDegree≤357229 ∧
   C0.natDegree≤4551529∧C1.natDegree≤4551529∧C2.natDegree≤4551529∧C3.natDegree≤4551529 ∧
   ∀ z∈U,(∃ h:K[X],f.a z=h*A∧f.b z=h*(B0+zc47 q z*B1) ∧
    f.c z=h*cubic47 (zc47 q z) C0 C1 C2 C3) ∧
    f.H^3∣cubic47 (zc47 q z) C0 C1 C2 C3+A*(f.Y0+C (z^q)*f.Y1)^4+
    f.H*(B0+zc47 q z*B1)*(f.Y0+C (z^q)*f.Y1)^2:=by
 obtain ⟨u,v,r,rn,h⟩:=lin
 have pair:Pair47 f True r 0 u v 0:=by
  refine ⟨?_,?_,fun _=> ⟨rfl,rfl⟩,fun n=> (n trivial).elim⟩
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
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
structure LinearJet where
 A:K[X]
 B₀:K[X]
 B₁:K[X]
 C₀:K[X]
 C₁:K[X]
 P:K[X]
 h:K→K[X]
 an:A≠0
 ad:A.natDegree≤357229
 b0d:B₀.natDegree≤357229
 b1d:B₁.natDegree≤357229
 c0d:C₀.natDegree≤4551529
 c1d:C₁.natDegree≤4551529
 pd:P.natDegree≤2454377
 ea: ∀z∈S,f.a z=h z*A
 eb: ∀z∈S,f.b z=h z*(B₀+zc47 q z*B₁)
 ec: ∀z∈S,f.c z=h z*(C₀+zc47 q z*f.H*P+zc47 q z^2*C₁)
 j0:f.H^3∣C₀+A*f.Y0^4+f.H*B₀*f.Y0^2
 j1:f.H^3∣C₁+A*f.Y1^4+f.H*B₁*f.Y1^2
 j2:f.H^2∣P+(B₀*f.Y1^2+B₁*f.Y0^2)
theorem linearJet (hq:q=1∨q=2) (hs:100000000≤ S.card) (lin:f.Linear):
  ∃ U:Finset K,∃sub:U⊆S,70000000≤ U.card∧S.card≤ U.card+30000000∧Nonempty (f.restrict sub).LinearJet:=by
 obtain ⟨U,sub,sz,A,B0,B1,C0,C1,C2,C3,an,ad,d0,d1,e0,e1,e2,e3,h⟩:=
  f.normLinear hq hs lin
 let D0:=C0+A*f.Y0^4+f.H*B0*f.Y0^2
 let D1:=C1+f.H*(B0*f.Y1^2+B1*f.Y0^2)
 let D2:=C2+A*f.Y1^4+f.H*B1*f.Y1^2
 have div (z:K) (hz:z∈U):f.H^3∣cubic47 (zc47 q z) D0 D1 D2 C3:=by
  convert (h z hz).2 using 1
  unfold cubic47 D0 D1 D2 zc47
  rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow _ _ 2 2,add_pow_char _ _ 2]
  ring
 obtain ⟨j0,j2,j1,h3⟩:=cubic47_dvd hq (by omega:4≤ U.card) div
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
 have pd:P.natDegree≤2454377:=by
  by_cases pn:P=0
  ·simp[pn]
  have cubicCap69 (z:K) (hz:z∈U):
    (cubic47 (zc47 q z) C0 C1 C2 C3).natDegree≤2454377+f.H.natDegree:=by
   obtain ⟨g,ga,_,gc⟩:=(h z hz).1
   have gn:g≠0:=by
    intro hn
    exact f.an z (sub hz) (by rw[ga,hn,zero_mul])
   by_cases cz:cubic47 (zc47 q z) C0 C1 C2 C3=0
   ·rw[cz,natDegree_zero];omega
   have cap:=f.cf z (sub hz)
   rw[gc,natDegree_mul gn cz] at cap
   omega
  have bound:=(cubic47_deg hq (by omega:4≤U.card) cubicCap69).2.1
  rw[ep,natDegree_mul f.hn pn] at bound
  omega
 have jP:f.H^2∣P+(B0*f.Y1^2+B1*f.Y0^2):=by
  unfold D1 at j2
  rw[ep,←mul_add,pow_succ' f.H 2,mul_dvd_mul_iff_left f.hn] at j2
  exact j2
 choose! g ga gb gc using fun z hz=> (h z hz).1
 refine ⟨U,sub,by omega,sz,A,B0,B1,C0,C2,P,g,an,ad,d0,d1,e0,e2,pd,ga,gb,?_,j0,j1,jP⟩
 intro z hz
 change f.c z=g z*(C0+zc47 q z*f.H*P+zc47 q z^2*C2)
 rw[gc z hz,cubic47,z3,ep]
 ring
end Family47
namespace AbForce48
def peaks (D:KerD45Data):=Finset.univ.filter fun i:I=>3≤ D.k i
theorem peaks_Q (S:KerD45Syzygy D):
  (loc (off S)*loc (highPlaneSites S))^4*(loc (off S))^4 *loc (peaks D)^8∣S.Q2.comp (X^2):=by
 let G:=highPlaneSites S
 let O:=off S
 let w (i:I):=(if i∈O then 8 else 0)+(if i∈G then 4 else 0)+(if 3≤ D.k i then 8 else 0)
 have he:(∏ i:I,(X-C (BinaryIRSProfile.domain i))^w i) =
   (loc O*loc G)^4*(loc O)^4*loc (peaks D)^8:=by
  have ofil:Finset.univ.filter (fun i=> i∈O)=O:=by ext;simp
  have gfil:Finset.univ.filter (fun i=> i∈G)=G:=by ext;simp
  simp only[w,pow_add,Finset.prod_mul_distrib]
  have pi (x:K[X]) (h:Prop) [Decidable h] (k:ℕ):
    x^(if h then k else 0)=(if h then x^k else 1):=by split<;>simp
  simp only[pi]
  rw[← Finset.prod_filter,← Finset.prod_filter,← Finset.prod_filter,ofil,gfil,Finset.prod_pow,Finset.prod_pow,Finset.prod_pow]
  unfold loc peaks;ring
 rw[←he]
 apply Finset.prod_dvd_of_coprime
 ·intro i _ j _ hij
  apply IsCoprime.pow
  let x:=BinaryIRSProfile.domain i
  let y:=BinaryIRSProfile.domain j
  have hn:y-x≠0:=sub_ne_zero.mpr (fun h=> hij (BinaryIRSProfile.domain.injective h.symm))
  refine ⟨C (y-x)⁻¹,-C (y-x)⁻¹, ?_⟩
  change C (y-x)⁻¹*(X-C x)+ -C (y-x)⁻¹*(X-C y)=1
  calc
   _=C (y-x)⁻¹*C (y-x):=by rw[map_sub];ring
   _=1:=by rw[← map_mul,inv_mul_cancel₀ hn,map_one]
 intro i _
 by_cases out:i∈O
 ·obtain ⟨hi,hn⟩:=(Finset.mem_filter.mp out).2
  have ng:i∉G:=fun h=> hn (Finset.mem_filter.mp h).1
  have no: ¬S.isU0 i:=fun h=> hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U1 i no)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,ng]
  split_ifs<;>omega
 by_cases inn:i∈G
 ·have hi:=(Finset.mem_filter.mp inn).2
  have d:=(pow_dvd_comp_X_sq_iff _ _ _).mpr (S.pow_dvd_Q2_U0 i)
  apply (pow_dvd_pow _ _).trans d
  simp[w,out,inn]
  split_ifs<;>omega
 have low:D.k i<2:=by
  by_contra! h
  exact out (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,fun hi=>inn (Finset.mem_filter.mpr ⟨hi,h⟩)⟩)
 simp[w,out,inn,show ¬3≤ D.k i by omega]
end AbForce48
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
def low51:ℕ:=2097152-f.H.natDegree
theorem short47 (z:K) (hz:z∈S) (N T:K[X]) (tn:T≠0)
  (nd:N.natDegree≤1405803) (td:T.natDegree≤357229)
  (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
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
  have e:=natDegree_mul_le.trans (Nat.add_le_add f.hu (f.bd _ hz))
  rw[natDegree_pow] at d h
  omega
 have c:(f.c z*T^4).natDegree<3*f.H.natDegree:=by
  apply lt_of_le_of_lt natDegree_mul_le
  rw[natDegree_pow]
  have:=f.cd _ hz
  omega
 have d:W.natDegree<3*f.H.natDegree:=
  lt_of_le_of_lt (natDegree_add_le _ _) (max_lt
   (lt_of_le_of_lt (natDegree_add_le _ _) (max_lt a b)) c)
 have:=f.hd
 omega
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem flat_of_many (hs:1≤ S.card):(j.B₀*j.B₁).derivative=0:=by
 by_contra n
 obtain ⟨z,hz⟩:=Finset.card_pos.mp hs
 obtain ⟨T,te⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (j.B₀*j.B₁))
 let B:=j.B₀+zc47 q z*j.B₁
 obtain ⟨N,ne⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (B*j.P))
 have tn:T≠0:=by intro h;rw[h,zero_pow (by decide:2≠0)] at te;exact n te
 have td:T.natDegree≤357229:=by
  have m:=((natDegree_derivative_le (j.B₀*j.B₁)).trans (Nat.sub_le _ _)).trans
    (natDegree_mul_le.trans (Nat.add_le_add j.b0d j.b1d))
  rw[te,natDegree_pow] at m
  have:=f.hd
  omega
 have nd:N.natDegree≤1405803:=by
  have b:B.natDegree≤357229:=by
   exact (natDegree_add_le _ _).trans (max_le j.b0d
    (natDegree_mul_le.trans (by rw[zc47_deg,zero_add];exact j.b1d)))
  have m:=((natDegree_derivative_le (B*j.P)).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans (Nat.add_le_add b j.pd))
  rw[ne,natDegree_pow] at m
  omega
 apply f.short47 z hz N T tn nd td
 obtain ⟨v,e⟩:=j.j2
 have g:B*j.P+(j.B₀^2*f.Y1^2+zc47 q z*j.B₁^2*f.Y0^2+j.B₀*j.B₁*(f.msg z)^2)=
   f.H^2*(B*v):=by
  rw[msg,add_pow_char _ _ 2]
  unfold B zc47
  linear_combination (j.B₀+C (z^q)^2*j.B₁)*e
 have r:=congrArg derivative g
 rw[derivative_add,ne,derivative_add,derivative_add,derivative_mul,derivative_square,
   derivative_square,zero_mul,mul_zero,zero_add,derivative_mul,derivative_square,
   derivative_mul,zc47,derivative_square,derivative_square,zero_mul,mul_zero,zero_add,mul_zero,
   add_zero,zero_add,derivative_mul (f:=j.B₀*j.B₁),te,derivative_square,mul_zero,add_zero,
   zero_mul,zero_add,derivative_mul (f:=f.H^2),derivative_square,zero_mul,zero_add] at r
 exact ⟨_,r⟩
end LinearJet
end Family47
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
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
 rw[←pow_succ' f.H 2] at m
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
private theorem sq_pair {a b:K[X]} (cop:IsCoprime a b)
  (flat:(a*b).derivative=0): ∃ v:K[X],a=v^2:=by
 apply (derivative_eq_zero_iff_sq _).mp
 rw[derivative_mul] at flat
 have d:a∣a.derivative:=
  cop.dvd_of_dvd_mul_right (show a∣a.derivative*b by
   rw[(eq_neg_of_add_eq_zero_left flat).trans (CharTwo.neg_eq _)]
   exact dvd_mul_right _ _)
 by_cases h:a.natDegree=0
 ·exact derivative_of_natDegree_zero h
 by_contra n
 exact (not_lt_of_ge (natDegree_le_of_dvd d n)) (natDegree_derivative_lt h)
theorem pencil (hard:f.Hard) (sz:1≤ S.card):Nonempty j.Pencil:=by
 have active:j.B₀≠0∨j.B₁≠0:=by
  obtain ⟨z,hz⟩:=Finset.card_pos.mp sz
  obtain ⟨_,_,_,h⟩:=hard
  by_contra! h0
  exact (h z hz).1 (by rw[j.eb _ hz,h0.1,h0.2,mul_zero,zero_add,mul_zero])
 obtain ⟨g,u,v,gn,cop,e,e'⟩:=Span47.split_pair active
 have flat:=j.flat_of_many sz
 rw[e,e',show g*u*(g*v)=g^2*(u*v) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add] at flat
 have uv:=(mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ gn)
 obtain ⟨r₀,e0⟩:=sq_pair cop uv
 obtain ⟨r₁,e1⟩:=sq_pair cop.symm (by rw[mul_comm];exact uv)
 rw[e0,e1] at cop
 rw[e0] at e
 rw[e1] at e'
 have cp:IsCoprime r₀ r₁:=IsCoprime.mono
   (dvd_pow_self _ (by decide:2≠0)) (dvd_pow_self _ (by decide:2≠0)) cop
 have gd:g.natDegree≤357229:=by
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
  rw[derivative_add,derivative_square,add_zero,derivative_mul (f:=f.H^2),
    derivative_square,zero_mul,zero_add] at d
  by_contra n
  have lb:=natDegree_le_of_dvd (show f.H^2∣(g*j.P).derivative from ⟨_,d⟩) n
  rw[natDegree_pow] at lb
  have:=natDegree_derivative_le (g*j.P)
  have:=natDegree_mul_le.trans (Nat.add_le_add gd j.pd)
  have:=f.hd
  omega
 obtain ⟨L,hL⟩:=(derivative_eq_zero_iff_sq _).mp dz
 refine ⟨g,r₀,r₁,gn,cp,e,e',L,hL,?_⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[add_pow_char _ _ 2,add_comm,←hL]
 exact ⟨_,E⟩
end
section
theorem polar:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=0:=by
 obtain ⟨u0,e0⟩:=j.j0
 obtain ⟨u1,e1⟩:=j.j1
 obtain ⟨u2,e2⟩:=j.j2
 have E:j.B₁^2*j.C₀+j.B₀^2*j.C₁+j.A*j.P^2+f.H*j.B₀*j.B₁*j.P=
   f.H^3*(j.B₁^2*u0+j.B₀^2*u1+j.A*f.H*u2^2+j.B₀*j.B₁*u2):=by
  have d:=congrArg (fun x:K[X]=> x^2) e2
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
 have w:W.natDegree≤3*f.H.natDegree-1:=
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
  rw[derivative_square,derivative_mul] at d
  rw[derivative_mul,derivative_mul (f:=A*G) (g:=g)]
  linear_combination A*G*d-A*G*g.derivative*P*CharTwo.two_eq_zero (R:=K[X])
 have ec:g^2*(V^4*(A*C)+U^4*(A*D)+U^2*V^2*(A*G*P))= (A*P)^2:=by
  linear_combination A*e-(A*P)^2*CharTwo.two_eq_zero (R:=K[X])
 have dc:=congrArg derivative ec
 rw[derivative_square,derivative_mul,derivative_square,zero_mul,zero_add,
  derivative_add,derivative_add,derivative_mul (f:=V^4),derivative_fourth,
  zero_mul,zero_add,derivative_mul (f:=U^4),derivative_fourth,zero_mul,zero_add,
  derivative_mul (f:=U^2*V^2),derivative_mul (f:=U^2),derivative_square,derivative_square,
  zero_mul,mul_zero,zero_add,zero_mul,zero_add] at dc
 have cd:=(mul_eq_zero.mp dc).resolve_left (pow_ne_zero _ gn)
 have ed:g^2*(V^4*(G*g*C)+U^4*(G*g*D))+P^2*(A*G*g)=
   (G*g*U*V)^2*Q^2:=by
  rw[←gp]
  linear_combination G*g*e-(G*g*U*V)^2*(g*P)*CharTwo.two_eq_zero (R:=K[X])
 have dd:=congrArg derivative ed
 simp only[derivative_add,derivative_mul,derivative_square,derivative_fourth,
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
    derivative_mul (f:=A*G*g),derivative_square,mul_zero,add_zero,
    derivative_mul (f:=G*g*X₂),derivative_square,mul_zero,add_zero]
  ring
 rw[norm,norm]
 have e2:=congrArg (fun t:K[X]=> t^2) ee
 change (_:K[X])^2=(_+_)^2 at e2
 rw[add_pow_char _ _ 2] at e2
 have p2:=congrArg (fun t:K[X]=> t^2) pm
 change (_:K[X])^2=_^2 at p2
 apply mul_left_cancel₀ (pow_ne_zero 2 gn)
 linear_combination g^2*e2+U^4*V^4*p2+U^4*V^4*(A*G*g).derivative*dd' -
  (g^2*U^8*V^4*(A*G*g).derivative*(G*g*D).derivative)*CharTwo.two_eq_zero (R:=K[X])
end
section
def q0:=(j.A*f.H*p.g).derivative
theorem deal_z (z:K) (hz:z∈S):
  (j.h z*(p.r z)^2)^4∣discr (f.a z) (f.H*f.b z) (f.c z):=by
 have cop:IsCoprime (p.r z) p.r₁:=p.cop.add_mul_right_left _
 have d:=deal _ _ _ _ _ _ _ _ _ p.gn cop p.lp (p.cr z)
 have e:discr (f.a z) (f.H*f.b z) (f.c z) =
   (j.h z)^4*discr j.A (f.H*p.g*(p.r z)^2) (j.Pz z):=by
  rw[j.ea _ hz,p.br z hz,show f.c z=j.h z*j.Pz z from j.ec _ hz]
  have rule (h u v:K[X]):(h*u*(h*v)).derivative=h^2*(u*v).derivative:=by
   rw[show h*u*(h*v)=h^2*(u*v) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add]
  rw[show f.H*(j.h z*p.g*(p.r z)^2)=j.h z*(f.H*p.g*(p.r z)^2) by ring]
  unfold discr
  rw[rule,rule,rule]
  ring
 rw[e,mul_pow,←pow_mul]
 exact mul_dvd_mul_left _ d
theorem plane_z (z:K) (hz:z∈S) {D:KerD45Data} (s:KerD45Syzygy D)
  (a:f.a z=D.gj 2) (b:f.H*f.b z=D.gj 1):
  delta s∣j.h z*(p.r z)^2*p.q0*s.R:=by
 let m:=j.h z*s.R
 have ea:=syzygy_derivative s 2
 have eb:=syzygy_derivative s 1
 rw[←a,j.ea z hz,show j.h z*j.A*s.R=j.A*m by unfold m;ring] at ea
 rw[←b,p.br z hz,show f.H*(j.h z*p.g*(p.r z)^2)*s.R=
  (p.r z)^2*(f.H*p.g*m) by unfold m;ring,
  derivative_mul,derivative_square,zero_mul,zero_add] at eb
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
theorem k_cover {K0 u Q B D R E:K[X]} (kn:K0≠0) (n:u≠0)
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
end Family47
end
section
set_option maxHeartbeats 1950000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
local notation "L" => AlgebraicClosure K
local notation "ι" => algebraMap K L
theorem select60 (j:f.LinearJet) (pa:Span47.Param47 S 84 f.a) (T:K[X]) (tn:T≠0)
 (V:Finset K) (sub:V⊆S) (sz:84*T.natDegree<V.card):
 ∃W⊆V,V.card≤W.card+84*T.natDegree ∧
  ∃B:K[X],∃m:K→K[X],B≠0∧∀z∈W,j.h z=B*m z∧IsCoprime (m z) T:=by
 obtain ⟨W,wv,n,all⟩:=pa.select_v4roots ι sub (Finset.card_pos.mp (by omega))
  (fun z hz=>f.an z (sub hz)) T
 rw[mul_comm _ 84] at n
 have ws:=wv.trans sub
 obtain ⟨y,hy⟩:=Finset.card_pos.mp (show 0<W.card by omega)
 have yn:=j.hn y (ws hy)
 let B:=EuclideanDomain.gcd (j.h y) (T^357229)
 have bn:B≠0:=ne_zero_of_dvd_ne_zero yn (EuclideanDomain.gcd_dvd_left _ _)
 have same (z:K) (hz:z∈W) (x:L) (a:0<v4 ι x T):v4 ι x (j.h z)=v4 ι x (j.h y):=by
  have r:=all z hz y hy x (Multiset.mem_toFinset.mpr ((mem_roots (mapN ι tn)).mpr ((vroot ι x tn).mp a)))
  have h:v4 ι x (f.a z)=v4 ι x (f.a y):=congrArg Nat.cast r
  rw[j.ea z (ws hz),j.ea y (ws hy),vmul _ _ (j.hn z (ws hz)) j.an,vmul _ _ yn j.an] at h
  exact add_right_cancel h
 have dv (z:K) (hz:z∈W):B∣j.h z:=by
  apply at4_dvd47 ι bn
  intro x _
  by_cases a:0<v4 ι x T
  ·rw[same z hz x a];exact vdvd ι x yn (EuclideanDomain.gcd_dvd_left _ _)
  have h:=vdvd ι x (pow_ne_zero 357229 tn) (show B∣T^357229 from EuclideanDomain.gcd_dvd_right _ _)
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
  have bd:=(Span47.Square.vmax47 ι x _ yn).trans (Int.ofNat_le.mpr hd)
  have g:At4 ι x B (v4 ι x (j.h y)):=by
   rw[show B=_ from EuclideanDomain.gcd_eq_gcd_ab (j.h y) (T^357229)]
   exact (((a4 ι x _).mul (a40 ι x _)).weaken (by omega)).add
    ((((a4 ι x T).pow 357229).mul (a40 ι x _)).weaken (by omega))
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
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitLinFixed60

section UnitLinPiece60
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
section
set_option maxHeartbeats 1950000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
theorem hdeg2 (r:f.Rich) (z:K) (hz:z∈S) (D:KerD45Data)
  (a₀:f.a z=D.gj 2) (b₀:f.H*f.b z=D.gj 1) (c₀:f.c z=D.gj 0):
  (j.h z).natDegree+3*f.H.natDegree≤ cost D+6053856:=by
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
   ((pow_dvd_pow _ (by decide:3≤4)).trans (pow_dvd_pow_of_dvd jp _)) _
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
 have n:j.h z*v≠0:=by rw[←eq];exact r.fn z hz
 have d:=natDegree_le_of_dvd fit (right_ne_zero_of_mul n)
 rw[natDegree_pow] at d
 obtain ⟨ax,bx,cx⟩:=degABC D
 rw[←a₀] at ax
 rw[←b₀] at bx
 rw[←c₀] at cx
 have b1:=natDegree_mul_le (p:=f.a z) (q:=p^4)
 have b2:=natDegree_mul_le (p:=f.H*f.b z) (q:=p^2)
 rw[natDegree_pow] at b1 b2
 have c:=(natDegree_add_le _ _).trans
  (max_le_max ((natDegree_add_le _ _).trans (max_le_max b1 b2)) cx)
 rw[eq,natDegree_mul (j.hn z hz) (right_ne_zero_of_mul n)] at c
 have:p.natDegree≤1048575:=r.pd z hz
 have:=r.jd z hz
 norm_num[wY] at c ax bx
 omega
namespace Pencil
variable {j} (p:j.Pencil)
theorem site_dvd52 (A:Finset I):loc A∣Ndom:=by
 rw[show Ndom=loc Finset.univ by unfold Ndom;rfl,←pow_one (loc A)]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 exact loc_factor i _ (Finset.mem_univ _)
open AbForce48
theorem extra_hits52 (s:KerD45Syzygy D) (C₀:K[X])
  (qe:s.Q2.comp (X^2)=(loc (off s)*loc (highPlaneSites s))^4*(loc (off s))^4*
   (loc (peaks D)^4*C₀)^2):
  ∃A:Finset I,1477300≤A.card+D.n0+(loc (off s)).natDegree∧loc A∣s.UP*C₀:=by
 let A:=D.Az.filter fun i=>D.k i≠0∧i∉off s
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
  have size:1477300≤ D.Az.card:=D.hAz_card
  have h1:=(Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2:=Finset.card_union_le A zeroSet
  have zd:zeroSet.card=D.n0:=by unfold zeroSet n0;congr 1
  rw[loc_deg,←zd]
  omega
 rw[←pow_one (loc A)]
 apply loc_dvd_pow
 intro i hi
 rw[pow_one]
 obtain ⟨ia,kn,out⟩:=Finset.mem_filter.mp hi
 by_cases e:s.isU0 i
 ·exact dvd_mul_of_dvd_left (s.dvd_UP_of_isU0 i ia e) _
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
 have d:=s.pow_dvd_Q2_U1 i e
 simp only[k,one_ne_zero,ite_false,ite_true,pow_one] at d
 have z:(s.Q2.comp (X^2)).eval (BinaryIRSProfile.domain i)=0:=by
  rw[eval_comp,eval_pow,eval_X]
  exact dvd_iff_isRoot.mp d
 have mg:=miss (highPlaneSites s) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 have mp:=miss (peaks D) (fun h=>by have:=(Finset.mem_filter.mp h).2;omega)
 apply dvd_mul_of_dvd_right
 rw[dvd_iff_isRoot,IsRoot]
 rw[qe] at z
 simpa [eval_mul,eval_pow,miss _ out,mg,mp] using z
theorem r_split (hard:f.Hard) (z:K) (hz:z∈S)
  (gr:IsCoprime (p.r z) (Ndom*p.q0)):
  ∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
  u0.natDegree+2*(p.r z).natDegree≤198326∧3*(p.r z).natDegree+(j.h z).natDegree≤445258∧(j.h z).natDegree≤220287∧
  (∀K0:ℕ,K0+202185≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤96800∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤642964)∧
  2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1253337∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1453044:=by
 intro u0 a0 e0 cop0
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z hz
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z hz,n,zero_pow (by decide:2≠0),mul_zero]
 have cn:=(cop0.of_mul_right_right.mul_left (gr.of_mul_right_right.pow_left (m:=2)))
 have cp:=(cop0.of_mul_right_left.mul_left (gr.of_mul_right_left.pow_left (m:=2)))
 have nn:a0*u0≠0:=e0 ▸ j.hn z hz
 have un:=right_ne_zero_of_mul nn
 have sr:=pow_ne_zero 2 rn
 obtain ⟨u,eu⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 0))
 obtain ⟨v,ev⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 2*D.gj 1))
 obtain ⟨w,ew⟩:=(derivative_eq_zero_iff_sq _).mp (derivative_twice_zero (D.gj 1*D.gj 0))
 obtain ⟨C0,nc,ic,deg⟩:=split_Q47 s u v w eu.symm ev.symm ew.symm
 obtain ⟨t⟩:=shift47 s
 have eq:discr (f.a z) (f.H*f.b z) (f.c z)=(u^2+v*w)^2:=by
  rw[discr,a,b,c,eu,ev,ew,add_pow_char _ _ 2,mul_pow]
 let m:=loc (highPlaneSites s)^2*loc (off s)^4*C0
 have dm:(j.h z*p.r z^2)^2∣delta s*m:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,show delta s*m=u^2+v*w by unfold m;rw[ic];ring,←eq]
  exact p.deal_z z hz
 have pl:=p.plane_z z hz s a b
 rw[e0,mul_assoc a0] at dm pl
 have uprod:u0*p.r z^2∣s.UP*m:=k_cover (left_ne_zero_of_mul nn) (mul_ne_zero un sr) dm pl cn
 have cg:=cp.of_isCoprime_of_dvd_right (site_dvd52 (highPlaneSites s))
 have co:=cp.of_isCoprime_of_dvd_right (site_dvd52 (off s))
 have hit:u0*p.r z^2∣s.UP*C0:=by
  apply (cg.pow_right.mul_right co.pow_right).dvd_of_dvd_mul_left
   (y:=loc (highPlaneSites s)^2*loc (off s)^4)
  convert uprod using 1
  unfold m
  ring
 have qe:s.Q2.comp (X^2)=(loc (off s)*loc (highPlaneSites s))^4*(loc (off s))^4*C0^2:=by
  obtain ⟨ab,ac,bc⟩:=native_Wronskians s
  have hh:(u^2+v*w)^2=(delta s)^2*s.Q2.comp (X^2):=by
   rw[add_pow_char _ _ 2,mul_pow,←eu,←ev,←ew,ab,ac,bc]
   unfold delta KerD45Syzygy.Q2
   rw[add_comp,mul_comp,pow_comp]
   ring
  apply mul_left_cancel₀ (pow_ne_zero 2 (delta_nonzero s))
  rw[←hh,ic]
  ring
 have pk:loc (peaks D)^8∣C0^2:=by
  have e:=peaks_Q s
  rw[qe] at e
  exact (mul_dvd_mul_iff_left (mul_ne_zero
   (pow_ne_zero _ (mul_ne_zero (loc_nonzero _) (loc_nonzero _)))
   (pow_ne_zero _ (loc_nonzero _)))).mp e
 have pk4:loc (peaks D)^4∣C0:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul]
  exact pk
 obtain ⟨C',e⟩:=pk4
 have cn':C'≠0:=right_ne_zero_of_mul (show loc (peaks D)^4*C'≠0 by rw[←e];exact nc)
 rw[e] at qe deg hit
 obtain ⟨A,load,fa⟩:=extra_hits52 s C' qe
 have ca:=cp.of_isCoprime_of_dvd_right (site_dvd52 A)
 have cp3:=cp.of_isCoprime_of_dvd_right (site_dvd52 (peaks D))
 have kept:u0*p.r z^2∣s.UP*C':=by
  rw[mul_left_comm] at hit
  exact cp3.pow_right.dvd_of_dvd_mul_left hit
 have d:=natDegree_le_of_dvd (ca.mul_dvd kept fa) (mul_ne_zero s.UP_ne_zero cn')
 rw[natDegree_mul (mul_ne_zero un sr) (loc_nonzero _),natDegree_mul un sr,natDegree_pow,
  loc_deg,natDegree_mul s.UP_ne_zero cn'] at d
 have tc:=t.ld
 rw[←natDegree_mul (loc_nonzero _) t.ln,←t.lu] at tc
 rw[natDegree_mul (pow_ne_zero _ (loc_nonzero _)) cn',natDegree_pow,loc_deg,
  show (peaks D).card=D.n3 by unfold peaks n3;congr 1,loc_deg (low D),low_card] at deg
 have hj:=j.hdeg2 rich z hz D a b c
 unfold wY at tc
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨overall,strong,fund,short,gap⟩:=cap
 rw[←a] at fund gap
 have paid:u0.natDegree+2*(p.r z).natDegree+4*D.n3+428410≤2*cost D+2*(D.n0+D.n1)+D.n0:=by omega
 have dc:=(degABC D).1
 rw[←a] at dc
 unfold low51
 clear * - lowd paid dc strong short hh hj overall fund gap
 have hsub:2097152-f.H.natDegree=D.n0+D.n1:=by omega
 refine ⟨by linarith,by linarith,by linarith,?_,by rw[hsub];linarith,by linarith⟩
 intro k ka kd
 rcases fund.2 with step|step <;> constructor <;> linarith
end Pencil
end LinearJet
end
end Family47
end
section
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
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
 rem60:∀u0 a0:K[X],j.h z=a0*u0→IsCoprime u0 (Ndom*p.q0)→
   u0.natDegree+2*(p.r z).natDegree≤198326
 rg:2*(p.r z).natDegree≤198326
 hr:3*(p.r z).natDegree+(j.h z).natDegree≤445258
 hw:(j.h z).natDegree≤220287
 joint53:(j.h z).natDegree+f.H.natDegree≤2232205
 fund53:∀K0:ℕ,K0+202185≤(f.a z).natDegree→
   K0+(denominator (f.a z)).natDegree=(f.a z).natDegree→
   K0+f.low51≤96800∧2*(j.h z).natDegree+2*(p.r z).natDegree+3*K0≤642964
 bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1072109+(denominator (f.a z)).natDegree
 pay51:2*(j.h z).natDegree+4*(p.r z).natDegree+2*(f.a z).natDegree+f.low51≤1253337∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(f.a z).natDegree≤1453044
 aa51:(f.a z).natDegree+f.low51≤357229
 cc51:(f.c z).natDegree+f.low51≤4551529
 bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3736417≤2*f.H.natDegree
 pp:2*(f.a z).natDegree+5561574≤3*f.H.natDegree
 bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree≤357229
 py:j.P.natDegree+(j.h z).natDegree+f.low51≤2469801
 pw:j.P.natDegree+(j.h z).natDegree≤2454377
 cc70:(f.c z).natDegree+2*f.low51+(Twin.core47 (f.a z)).natDegree≤4608360
theorem gd:p.g.natDegree≤357229:=by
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
 obtain ⟨T,te⟩:=(derivative_eq_zero_iff_sq _).mp e
 have d:f.H∣T^2:=by rw[←te];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
 have div:f.H∣j.A*p.g:=by
  apply (mul_dvd_mul_iff_left f.hn).mp
  rw[show f.H*(j.A*p.g)=j.A*f.H*p.g by ring,te,←sq]
  exact pow_dvd_pow_of_dvd ((f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp d) 2
 have cap:=(natDegree_le_of_dvd div (mul_ne_zero j.an p.gn)).trans
  (natDegree_mul_le.trans (Nat.add_le_add j.ad p.gd))
 have:=f.hd
 omega
theorem pair_r (hq:q=1∨q=2) {y z:K} (h:y≠z):IsCoprime (p.r y) (p.r z):=by
 have unit:=zc47_unit hq h
 have en:IsUnit (x q y-x q z):=by
  have e:(x q y-x q z)^2=zc47 q y-zc47 q z:=by
   rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
   rfl
  rw[←e,sq] at unit
  exact isUnit_of_mul_isUnit_left unit
 exact Span47.coprime_labels p.cop en
theorem clean (hq:q=1∨q=2) (T:Finset K) (u:K[X]) (un:u≠0):
  ∃ U⊆T,T.card≤ U.card+u.natDegree∧∀ z∈U,IsCoprime (p.r z) u:=by
 have good {z y:K} (h:z≠y) {X₀:K[X]} (_d:X₀∣u)
   (z0:X₀∣p.r z) (y0:X₀∣p.r y):=(p.pair_r hq h).isUnit_of_dvd' z0 y0
 obtain ⟨U,sub,sz,e⟩:=Span47.generic_labels un p.r T good
 exact ⟨U,sub,sz,fun z hz=> (e z hz).symm⟩
theorem p_count (hard:f.Hard) (hq:q=1∨q=2):
  (S.filter fun z=> (min 2454377 (2469801-f.low51))< j.P.natDegree+(j.h z).natDegree).card≤3:=by
 let T:=S.filter fun z=> (min 2454377 (2469801-f.low51))< j.P.natDegree+(j.h z).natDegree
 by_contra! h
 change 3< T.card at h
 obtain ⟨z,hz,maxh⟩:=Finset.exists_min_image T (fun x=> (j.h x).natDegree)
  (Finset.card_pos.mp (by omega:0< T.card))
 have n:j.P≠0:=by
  intro e
  obtain ⟨u,v⟩:=Finset.mem_filter.mp hz
  rw[e,natDegree_zero] at v
  have w:=f.ad z u
  rw[j.ea _ u,natDegree_mul (j.hn z u) j.an] at w
  have:=f.hd
  unfold low51 at v
  omega
 have cap (y:K) (hy:y∈T):
   (cubic47 (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0).natDegree≤ f.H.natDegree+(min 2454377 (2469801-f.low51))-(j.h z).natDegree:=by
  have u:=(Finset.mem_filter.mp hy).1
  obtain ⟨_,_,rich,rt⟩:=hard
  obtain ⟨_,D,s,_,_,cy,h,cap,_,_⟩:=rt y u
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have c:=(degABC D).2.2
  rw[←cy] at c
  norm_num[wY] at c
  have:=cap.1
  have:=cap.2.1
  unfold low51
  have eq:cubic47 (zc47 q y) j.C₀ (f.H*j.P) j.C₁ 0=j.Pz y:=by unfold cubic47 Pz;ring
  rw[eq]
  by_cases v:j.Pz y=0
  ·simp[v]
  rw[show f.c y=j.h y*j.Pz y from j.ec y u,natDegree_mul (j.hn y u) v] at c
  have:=maxh y hy
  omega
 have d:=(cubic47_deg hq (by omega:4≤ T.card) cap).2.1
 rw[natDegree_mul f.hn n] at d
 have:=f.hd
 have:=(Finset.mem_filter.mp hz).2
 omega
end
section
theorem good_many (hard:f.Hard) (hq:q=1∨q=2) (hs:70000000≤ S.card):
  ∃ U:Finset K,S.card≤ U.card+10000000∧∀z∈U,p.Good z:=by
 obtain ⟨U,sub,sz,gr⟩:=p.clean hq S _ (mul_ne_zero ndomN p.qn)
 let B:=S.filter fun z=> (min 2454377 (2469801-f.low51))< j.P.natDegree+(j.h z).natDegree
 refine ⟨U \ B,?_,?_⟩
 ·have bc:B.card≤3:=p_count (j:=j) hard hq
  have gh:U.card≤(U \ B).card+B.card:=Finset.card_le_card_sdiff_add_card
  have qd:p.q0.natDegree≤_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
  have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add locator_degree.le qd)
  omega
 intro z hz
 obtain ⟨u,v⟩:=Finset.mem_sdiff.mp hz
 have t:=sub u
 have all:=p.r_split hard z t (gr z u)
 obtain ⟨rg,hr,hw,fund,pay⟩:=all 1 (j.h z) (mul_one _).symm isCoprime_one_left
 rw[natDegree_one,zero_add] at rg
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_⟩:=rt z t
 have cp:IsCoprime (p.r z) f.H:=(gr z u).of_mul_right_left.of_isCoprime_of_dvd_right ⟨rich.l,rich.hl.symm⟩
 have rn:p.r z≠0:=by intro n;apply bn;rw[p.br z t,n,zero_pow (by decide:2≠0),mul_zero]
 have bd:=f.bd z t
 rw[p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
  natDegree_mul (j.hn z t) p.gn,natDegree_pow] at bd
 have pp:2*(f.a z).natDegree+5561574≤3*f.H.natDegree:=by
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[a]
  have:=cap.2.1
  have:=cap.1
  have:=(degABC D).1
  omega
 have bg2:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+3736417≤2*f.H.natDegree:=by
  have:=f.hd
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have:=cap.2.1
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have a51:=(degABC D).1
 have c51:=(degABC D).2.2
 rw[←a] at a51
 rw[←c] at c51
 unfold wY at c51
 have b51:=cap.1
 have joint53:(j.h z).natDegree+f.H.natDegree≤2232205:=by
  have hj:=j.hdeg2 rich z t D a b c
  have:=cap.2.1
  have:=cap.1
  omega
 have bg53:4*((j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree)+f.low51≤
   1072109+(denominator (f.a z)).natDegree:=by
  have d:=(degABC D).2.1
  rw[←b,natDegree_mul f.hn bn,p.br z t,natDegree_mul (mul_ne_zero (j.hn z t) p.gn) (pow_ne_zero _ rn),
   natDegree_mul (j.hn z t) p.gn,natDegree_pow] at d
  unfold wY at d
  have cc:=cap.2.2.1.1
  rw[←a] at cc
  unfold low51
  omega
 have lim:j.P.natDegree+(j.h z).natDegree≤min 2454377 (2469801-f.low51):=by
  by_contra! h
  apply v
  exact Finset.mem_filter.mpr ⟨t,lt_of_not_ge (by omega)⟩
 have:=f.hd
 unfold low51 at lim
 refine ⟨t,cp,rn,fun _ _ a b=>(all _ _ a b).1,rg,hr,hw,joint53,fund,bg53,pay,by unfold low51;omega,by unfold low51;omega,bg2,pp,bd,by unfold low51;omega,by omega,?_⟩
 -- Both alternatives in the fundamental cost estimate improve the
 -- constant column when the core of the leading column is large.
 have fee:=cap.2.2.1.2
 have gap:=cap.2.2.2.2
 rw[←a] at fee gap
 have eq:=Twin.deggcd47 _ (f.an z t)
 unfold low51
 clear * - fee gap eq c51 a51 hh
 rcases fee with u|u <;> omega
def xh (z:K):=j.h z*p.r z
def d (z y:K):=(p.xh z*p.xh y).derivative
def wt (z y:K):=(p.r z)^2*(p.r y)^2*p.d z y
theorem dd (z y:K):(p.d z y).natDegree≤(j.h z).natDegree+(p.r z).natDegree+
  ((j.h y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem xhd {z:K} (hz:p.Good z):(p.xh z).natDegree≤288758:=by
 have:=hz.bg
 have:=hz.hw
 have:=hz.rg
 have:=hz.hr
 apply natDegree_mul_le.trans
 omega
theorem Ld {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree≤1405803:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg
 omega
theorem Ld51 {z:K} (hz:p.Good z):p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+641020≤f.H.natDegree:=by
 have d:=(natDegree_mul_le (p:=p.g) (q:=j.P))
 rw[p.lp,natDegree_pow] at d
 have:=hz.pw
 have:=hz.bg2
 omega
end
end Pencil
end LinearJet
end
end Family47
end
section
set_option maxHeartbeats 1950000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
theorem joint60 (hard:f.Hard) {z:K} (hz:p.Good z):
 (f.a z).natDegree+2*f.low51≤372653 ∧
 (f.c z).natDegree+2*f.low51≤4566953 ∧
 (j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+f.low51≤372651:=by
 obtain ⟨_,_,_,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,_⟩:=rt z hz.mem
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 obtain ⟨a1,b1,c1⟩:=degABC D
 rw[←a] at a1
 rw[←c] at c1
 rw[←b,natDegree_mul f.hn bn,p.br z hz.mem,natDegree_mul (mul_ne_zero (j.hn z hz.mem) p.gn) (pow_ne_zero _ hz.rn),
  natDegree_mul (j.hn z hz.mem) p.gn,natDegree_pow] at b1
 have:=cap.2.1
 have:=cap.1
 unfold wY at b1 c1
 unfold low51
 omega
theorem ld60 (hard:f.Hard) {z:K} (hz:p.Good z):
 p.L.natDegree+(j.h z).natDegree+(p.r z).natDegree+f.low51≤1421226:=by
 have d:=natDegree_mul_le (p:=p.g) (q:=j.P)
 rw[p.lp,natDegree_pow] at d
 have:=hz.py
 have:=(p.joint60 hard hz).2.2
 omega
theorem net65 (hard:f.Hard) {z:K} (hz:p.Good z) (B u:K[X])
 (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0)):
  3*(j.h z).natDegree≤322590+3*f.low51+B.natDegree∧
  100*u.natDegree≤7808000+69*f.low51:=by
 obtain ⟨_,_,rich,rt⟩:=hard
 obtain ⟨bn,D,s,a,b,c,h,cap,lowd,_,_,_,forced⟩:=rt z hz.mem
 have nn:B*u≠0:=eu ▸ j.hn z hz.mem
 have eqh:=congrArg natDegree eu
 rw[natDegree_mul (left_ne_zero_of_mul nn) (right_ne_zero_of_mul nn)] at eqh
 have du:u∣D.f1.eval D.P:=by
  rw[fp_eq,←a,←b,←c,j.ea z hz.mem,j.eb z hz.mem,j.ec z hz.mem,eu]
  refine ⟨B*(j.A*D.P^4+f.H*(j.B₀+zc47 q z*j.B₁)*D.P^2+
    (j.C₀+zc47 q z*f.H*j.P+zc47 q z^2*j.C₁)),by ring⟩
 obtain ⟨R,er⟩:=du
 have nr:u*R≠0:=by rw[←er];exact D.f1_eval_P_ne_zero
 have val (i:I) (hi:i∈D.Az):(X-C (BinaryIRSProfile.domain i))^(2*D.k i-1)∣R:=by
  have g:=D.pow_dvd_f1_eval_P i hi
  rw[er] at g
  have co:IsCoprime (X-C (BinaryIRSProfile.domain i)) u:=
   cop.of_mul_right_left.symm.of_isCoprime_of_dvd_left
    (show X-C (BinaryIRSProfile.domain i)∣Ndom by rw[show Ndom=loc Finset.univ by unfold Ndom;rfl];exact loc_factor i _ (Finset.mem_univ _))
  exact co.pow_left.dvd_of_dvd_mul_left g
 have ld:=sum_ord_le_natDegree_of_dvd D.Az BinaryIRSProfile.domain BinaryIRSProfile.domain.injective
   R (right_ne_zero_of_mul nr) _ val
 have sa:D.a1+3*D.a2+5*D.a3≤R.natDegree:=by
  have e:D.a1+3*D.a2+5*D.a3 =
    ∑ i∈D.Az,((if D.k i=1 then 1 else 0)+(if D.k i=2 then 3 else 0)+(if 3≤D.k i then 5 else 0)):=by
   rw[Finset.sum_add_distrib,Finset.sum_add_distrib]
   simp only[Finset.sum_ite,Finset.sum_const_zero,add_zero,Finset.sum_const,smul_eq_mul,mul_one]
   unfold a1 a2 a3;ring
  rw[e];apply le_trans _ ld;apply Finset.sum_le_sum;intro i _;split_ifs<;>omega
 have charge:u.natDegree+237600+2*D.n3≤cost D+3*D.n0+2*D.n1:=by
  have top:=D.natDegree_f1_eval_P_le
  rw[er,natDegree_mul (left_ne_zero_of_mul nr) (right_ne_zero_of_mul nr)] at top
  have sz:1477300≤D.Az.card:=D.hAz_card
  have cnt:=D.a_sum_eq_card
  have lim:=D.a_le_n
  clear * - sa top sz cnt lim forced
  unfold cost wY at *
  omega
 have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
  rw[h,loc_deg,nativeHighSites_card]
  have:=D.n_sum_eq_N
  unfold N at *
  omega
 have hj:=j.hdeg2 rich z hz.mem D a b c
 have paid:u.natDegree+2*(p.r z).natDegree≤198326:=hz.rem60 _ _ eu cop
 obtain ⟨overall,strong,fund,short,gap⟩:=cap
 have l:f.low51=D.n0+D.n1:=by unfold low51;omega
 rw[l]
 clear * - hh hj eqh charge strong short overall lowd
 constructor <;> linarith
/-- Recover the common factor even at roots of the squarefree grid.
The two contact polynomials have an extra copy of the overlap there. -/
private theorem retain66 {H B N T J:K[X]} (hs:Squarefree H) (nb:B≠0)
 (bt:B^2∣T) (bn:∀D:K[X],D∣H → D∣B → B*D^2∣H*N)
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
 have ab:IsCoprime A B:=by rw[eb]; exact ad.mul_right cp
 have vn:B*D∣N:=by
  have v:=bn D dh db
  rw[eh,show B*D^2=D*(B*D) by ring,mul_assoc D A N] at v
  exact (ab.mul_right ad).symm.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left dn).mp v)
 have vt:B*D∣T:=(show B*D∣B^2 by rw[sq];exact mul_dvd_mul_left _ db).trans bt
 have q:(B*D)^2∣H^2*J:=by
  rw[←hit]
  exact dvd_add (pow_dvd_pow_of_dvd vn _) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd vt _) _)
 rw[eh,mul_comm B D,mul_pow,mul_pow,mul_assoc (D^2) (A^2) J] at q
 have qa:B^2∣A^2*J:=(mul_dvd_mul_iff_left (pow_ne_zero 2 dn)).mp q
 exact ab.symm.pow_left.pow_right.dvd_of_dvd_mul_left qa

/-- The entire residual polynomial retains four powers of the common factor. -/
private theorem keepFour67 {B T J:K[X]} (bt:B^2∣T) (bj:B^2∣J) (m A H C:K[X]):
 B^4∣T^4*m+A*H*J^2+C*T^2*J:=by
 have t:B^4∣T^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul]
  exact pow_dvd_pow_of_dvd bt 2
 have j:B^4∣J^2:=by
  rw[show (4:ℕ)=2*2 from rfl,pow_mul]
  exact pow_dvd_pow_of_dvd bj 2
 refine dvd_add (dvd_add ?_ ?_) ?_
 ·exact dvd_mul_of_dvd_left (t.trans (pow_dvd_pow T (by decide:2≤4))) _
 ·exact dvd_mul_of_dvd_right j _
 ·exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right t _) _

theorem short60 (hard:f.Hard) {z:K} (hz:p.Good z) (N T:K[X]) (tn:T≠0)
 (nd:N.natDegree+f.low51≤1421233+(j.h z).natDegree)
 (td:T.natDegree+f.low51≤372653+(j.h z).natDegree)
 (B u:K[X]) (eu:j.h z=B*u) (cop:IsCoprime u (Ndom*p.q0))
 (bt:B^2∣T) (bn:∀D:K[X],D∣f.H → D∣B → B*D^2∣f.H*N) (hit:f.H^2∣N^2+T^2*(f.msg z)^2):False:=by
 obtain ⟨J,e⟩:=hit
 have E:N^2=T^2*(f.msg z)^2+f.H^2*J:=by
  rw[←e,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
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
 have bj:B^2∣J:=retain66 f.hs nb bt bn (f.msg z) e
 have br:B^4∣R:=keepFour67 bt bj m j.A f.H (j.B z)
 have n:W≠0:=by
  intro w
  apply f.noRoot z hz.mem N T tn
  rw[j.ea z hz.mem,show f.b z=j.h z*j.B z from j.eb z hz.mem,show f.c z=j.h z*j.Pz z from j.ec z hz.mem]
  unfold W at w
  linear_combination j.h z*w
 have d:f.H^3*B^4∣W:=by rw[dvd];exact mul_dvd_mul_left _ br
 have top:=natDegree_le_of_dvd d n
 rw[natDegree_mul (pow_ne_zero _ f.hn) (pow_ne_zero _ nb),natDegree_pow,natDegree_pow] at top
 have saved:=(p.net65 hard hz B u eu cop).2
 have eu':(j.h z).natDegree=B.natDegree+u.natDegree:=by
  have ne:B*u≠0:=eu ▸ j.hn z hz.mem
  rw[eu,natDegree_mul nb (right_ne_zero_of_mul ne)]
 -- Use the one-low-site bounds here to retain the gain from the coprime factor.
 have ad:=hz.aa51
 have cd:=hz.cc51
 have bb:=hz.bg
 have aa:=hz.joint53
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.low51=2097152:=by unfold low51;omega
 rw[j.ea z hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at ad
 have a:2*(j.A*N^4).natDegree<6*f.H.natDegree+8*B.natDegree:=by
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 natDegree_mul_le)
  rw[natDegree_pow]
  omega
 have b:2*(f.H*j.B z*T^2*N^2).natDegree<6*f.H.natDegree+8*B.natDegree:=by
  have d:=natDegree_mul_le (p:=f.H*j.B z*T^2) (q:=N^2)
  have h:=natDegree_mul_le (p:=f.H*j.B z) (q:=T^2)
  have e:=natDegree_mul_le (p:=f.H) (q:=j.B z)
  have b0:=(natDegree_mul_le (p:=p.g) (q:=p.r z^2))
  rw[natDegree_pow] at b0
  rw[←p.r2] at b0
  rw[natDegree_pow] at d h
  omega
 have c:2*(j.Pz z*T^4).natDegree<6*f.H.natDegree+8*B.natDegree:=by
  by_cases v:j.Pz z=0
  ·simp only[v,zero_mul,natDegree_zero];omega
  rw[show f.c z=j.h z*j.Pz z from j.ec z hz.mem,natDegree_mul (j.hn z hz.mem) v] at cd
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
end Family47
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitLinPiece60

section UnitLinScale60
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
namespace Pencil
variable {j} (p:j.Pencil)
section
theorem hsq (V U:K[X]) (h:f.H∣V):f.H^2∣(f.H*U*V).derivative:=by
 obtain ⟨W,e⟩:=h
 rw[e,show f.H*U*(f.H*W)=f.H^2*(U*W) by ring,derivative_mul,
    derivative_square,zero_mul,zero_add]
 exact dvd_mul_right _ _
section
structure Kept (z:K) where
 good:p.Good z
 M:K[X]
 md:M.natDegree+2*(p.r z).natDegree+675925≤2*f.H.natDegree
 hit:f.H^2∣M+(f.H*p.g*j.h z*f.msg z).derivative
theorem keep (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+675925≤2*f.H.natDegree) (z:K) (hz:p.Good z) (dvd:(p.r z)^2∣r.M1 z):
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
    derivative_square,zero_mul,zero_add,←mul_add] at e
  exact (hz.cop.symm.pow).dvd_of_dvd_mul_left e
def ofs (z y:K):=(x q z+x q y)*p.L
theorem ofs_deg (z y:K):(p.ofs z y).natDegree≤ p.L.natDegree:=by
 unfold ofs x
 apply natDegree_mul_le.trans
 rw[←map_add,natDegree_C,zero_add]
theorem ofs_hit (z y:K):
  f.H∣ p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y:=by
 convert dvd_mul_of_dvd_right p.hit (x q z+x q y) using 1
 unfold ofs Pencil.r msg x
 linear_combination p.g*(p.r₀*f.Y0+C (z^q)*C (y^q)*p.r₁*f.Y1)*
  CharTwo.two_eq_zero (R:=K[X])
def pair {z y:K} (a:p.Kept z) (b:p.Kept y):=
 p.xh y*a.M+p.xh z*b.M+(f.H*j.h z*j.h y*p.ofs z y).derivative
theorem pair_congr {z y:K} (a:p.Kept z) (b:p.Kept y):
  f.H^2∣p.pair a b+f.H*(p.g*((p.xh y).derivative*j.h z*f.msg z+
   (p.xh z).derivative*j.h y*f.msg y)):=by
 have v:=hsq (f:=f) _ (j.h z*j.h y) (p.ofs_hit z y)
 rw[show f.H*(j.h z*j.h y)*(p.g*(p.r y*f.msg z+p.r z*f.msg y)+p.ofs z y)=
    p.xh y*(f.H*p.g*j.h z*f.msg z)+p.xh z*(f.H*p.g*j.h y*f.msg y)+f.H*j.h z*j.h y*p.ofs z y
    by unfold xh;ring,derivative_add,derivative_add,
    derivative_mul (f:=p.xh y),derivative_mul (f:=p.xh z)] at v
 have d:=dvd_add (dvd_mul_of_dvd_right a.hit (p.xh y))
   (dvd_mul_of_dvd_right b.hit (p.xh z))
 convert dvd_sub v d using 1
 unfold pair
 linear_combination  (p.xh y*a.M+p.xh z*b.M)*CharTwo.two_eq_zero (R:=K[X])
theorem pair_solve {z y:K} (a:p.Kept z) (b:p.Kept y):
  ∃Q:K[X],p.pair a b=f.H*Q ∧
   f.H∣(p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y)+p.g*p.d z y*f.msg z:=by
 have e:=p.pair_congr a b
 obtain ⟨Q,eq⟩:=(dvd_add_left (dvd_mul_right f.H _)).mp
  ((dvd_pow_self _ (by decide:2≠0)).trans e)
 rw[eq,←mul_add,sq] at e
 have d:=(mul_dvd_mul_iff_left f.hn).mp e
 refine ⟨Q,eq,?_⟩
 convert dvd_add (dvd_mul_of_dvd_right d (p.r z))
   (dvd_mul_of_dvd_right (p.ofs_hit z y) ((p.xh z).derivative*j.h y)) using 1
 rw[Pencil.d,derivative_mul]
 have h:p.xh z=j.h z*p.r z:=rfl
 have h2:p.xh y=j.h y*p.r y:=rfl
 unfold xh
 linear_combination -(p.g*p.r z*(j.h z*p.r z).derivative*j.h y*f.msg y)*
   CharTwo.two_eq_zero (R:=K[X])
end
section
/-- The two differentiated terms cancel the derivative of the shared
factor in characteristic two, including along the contact grid. -/
private theorem combine66 (U V R:K[X]):
 R*(U*V).derivative+(U*R).derivative*V=U*(V*R).derivative:=by
 simp only [derivative_mul]
 linear_combination (U.derivative*V*R)*CharTwo.two_eq_zero (R:=K[X])

private theorem flat66 {D H B:K[X]} (dh:D∣H) (db:D∣B) (P:K[X]):
 D^2∣(H*B*P).derivative:=by
 obtain ⟨h,rfl⟩:=dh
 obtain ⟨b,rfl⟩:=db
 rw[show D*h*(D*b)*P=D^2*(h*b*P) by ring,derivative_mul,show (D^2).derivative=0 by rw[derivative_pow]; simp [CharTwo.two_eq_zero],zero_mul,zero_add]
 exact dvd_mul_right _ _

private theorem overlap66 {H B M N U V F G Q R S O:K[X]}
 (a:H^2∣M+(H*B*F).derivative) (b:H^2∣N+(H*B*G).derivative)
 (eq:B*V*S*M+B*U*R*N+(H*(B*U)*(B*V)*O).derivative=H*Q)
 (D:K[X]) (dh:D∣H) (db:D∣B):
 B*D^2∣H*(R*Q+(B*U*R).derivative*(B*V)*O):=by
 have mm:D^2∣M:=(dvd_add_left (flat66 dh db F)).mp ((pow_dvd_pow_of_dvd dh _).trans a)
 have nn:D^2∣N:=(dvd_add_left (flat66 dh db G)).mp ((pow_dvd_pow_of_dvd dh _).trans b)
 have eq1:H*(R*Q+(B*U*R).derivative*(B*V)*O)=
   B*(R*V*S*M+R*U*R*N)+
   (R*((B*U)*(H*(B*V)*O)).derivative+(B*U*R).derivative*(H*(B*V)*O)):=by
  rw[show (B*U)*(H*(B*V)*O)=H*(B*U)*(B*V)*O by ring]
  linear_combination -R*eq
 rw[eq1,combine66,show H*(B*V)*O*R=H*B*(V*O*R) by ring]
 exact dvd_add (mul_dvd_mul_left _ (dvd_add (dvd_mul_of_dvd_right mm _) (dvd_mul_of_dvd_right nn _)))
  (mul_dvd_mul (dvd_mul_right _ _) (flat66 dh db _))

theorem pair_kill (hard:f.Hard) {z y:K} (a:p.Kept z) (b:p.Kept y) (same:(p.r z).natDegree=(p.r y).natDegree)
 (less:(j.h y).natDegree≤(j.h z).natDegree)
 (B u v:K[X]) (eu:j.h z=B*u) (ev:j.h y=B*v) (cop:IsCoprime u (Ndom*p.q0)):
  p.d z y=0:=by
 by_contra ng
 obtain ⟨Q,eq,hit⟩:=p.pair_solve a b
 let V:=p.r z*Q+(p.xh z).derivative*j.h y*p.ofs z y
 let W:=p.g*p.d z y
 have hd:=f.hd
 have hu:=f.hu
 have lo:f.H.natDegree+f.low51=2097152:=by unfold low51;omega
 have bg:=(p.joint60 hard a.good).2.2
 have ld:=p.ld60 hard a.good
 have od:=p.ofs_deg z y
 have wd:W.natDegree+f.low51≤372653+(j.h z).natDegree:=by
  have ww:W.natDegree≤_:=natDegree_mul_le.trans (Nat.add_le_add (le_refl p.g.natDegree) (p.dd z y))
  omega
 have vd:V.natDegree+f.low51≤1421233+(j.h z).natDegree:=by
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
   change (p.pair a b).natDegree≤_ at h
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
     derivative_mul,derivative_square,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have bn:∀D:K[X],D∣f.H → D∣B → B*D^2∣f.H*V:=by
  unfold V xh
  rw[eu,ev]
  apply overlap66 (M:=a.M) (N:=b.M) (S:=p.r y)
    (F:=p.g*u*f.msg z) (G:=p.g*v*f.msg y)
  ·have h:=a.hit
   rw[eu,show f.H*p.g*(B*u)*f.msg z=f.H*B*(p.g*u*f.msg z) by ring] at h
   exact h
  ·have h:=b.hit
   rw[ev,show f.H*p.g*(B*v)*f.msg y=f.H*B*(p.g*v*f.msg y) by ring] at h
   exact h
  ·rw[←eq,pair,xh,xh,eu,ev]
 exact p.short60 hard a.good V W (mul_ne_zero p.gn ng) vd wd B u eu cop bt bn dv
end
end
section
variable (u:K→K[X]) {A:K[X]}
def smxh (z:K):=u z*p.r z
def smd (z y:K):=(p.smxh u z*p.smxh u y).derivative
def smwt (z y:K):=(p.r z)^2*(p.r y)^2*p.smd u z y
def smw (z y t:K):=u z*p.smd u y t
theorem smdflat (z y:K):(p.smd u z y).derivative=0:=derivative_twice_zero _
theorem smwtflat (z y:K):(p.smwt u z y).derivative=0:=by
 simp[smwt,derivative_mul,p.smdflat,derivative_square]
theorem smdd (z y:K):(p.smd u z y).natDegree≤(u z).natDegree+(p.r z).natDegree+
  ((u y).natDegree+(p.r y).natDegree):=
 ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans (natDegree_mul_le.trans
  (Nat.add_le_add natDegree_mul_le natDegree_mul_le))
theorem smwd (z y t:K):(p.smw u z y t).natDegree≤(u z).natDegree+
  ((u y).natDegree+(p.r y).natDegree+((u t).natDegree+(p.r t).natDegree)):=
 natDegree_mul_le.trans (Nat.add_le_add (le_refl _) (p.smdd u y t))
theorem smd_eq {z y:K} (ez:j.h z=A*u z) (ey:j.h y=A*u y):p.d z y=A^2*p.smd u z y:=by
 unfold d xh
 rw[ez,ey,show A*u z*p.r z*(A*u y*p.r y)=A^2*(p.smxh u z*p.smxh u y) by unfold smxh;ring,
  derivative_mul,derivative_square,zero_mul,zero_add]
 rfl
theorem smwtd {z y:K} (hz:p.Good z) (hy:p.Good y)
 (ez:j.h z=A*u z) (ey:j.h y=A*u y) (cz:IsCoprime (u z) (Ndom*p.q0))
 (cy:IsCoprime (u y) (Ndom*p.q0)):(p.smwt u z y).natDegree≤594978:=by
 apply natDegree_mul_le.trans
 have d:=(natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
 rw[natDegree_pow,natDegree_pow] at d
 have:=hz.rem60 _ _ ez cz
 have:=hy.rem60 _ _ ey cy
 have:=p.smdd u z y
 omega
def eTri (z y t:K):=p.smw u z y t+p.smw u y t z+p.smw u t z y
def fTri (z y t:K):=x q z*p.smw u z y t+x q y*p.smw u y t z+x q t*p.smw u t z y
def rTri (z y t:K):=(p.r z)^2*(p.r y)^2*(p.r t)^2
theorem rTriFlat (z y t:K):(p.rTri z y t).derivative=0:=by
 simp[rTri,derivative_mul,derivative_square]
theorem pencil_relation (z y t:K):
  p.r₀*p.eTri u z y t+p.r₁*p.fTri u z y t=0:=by
 have r:p.smxh u z*p.smd u y t+p.smxh u y*p.smd u t z+p.smxh u t*p.smd u z y=0:=by
  rw[smd,smd,smd,derivative_mul,derivative_mul,derivative_mul]
  linear_combination (p.smxh u z*p.smxh u y*(p.smxh u t).derivative+
   p.smxh u y*p.smxh u t*(p.smxh u z).derivative+p.smxh u t*p.smxh u z*(p.smxh u y).derivative)*
   CharTwo.two_eq_zero (R:=K[X])
 unfold eTri fTri smw
 unfold smxh Pencil.r at r
 linear_combination r
theorem tri_b (z y t:K): ∃B:K[X],
  p.eTri u z y t=p.r₁*B∧p.fTri u z y t=p.r₀*B:=by
 obtain ⟨u0,v,c⟩:=p.cop
 refine ⟨u0*p.fTri u z y t+v*p.eTri u z y t,?_,?_⟩
 ·have h:=p.pencil_relation u z y t
  rw[show p.r₁*(u0*p.fTri u z y t+v*p.eTri u z y t)=
   u0*(p.r₁*p.fTri u z y t)+v*p.r₁*p.eTri u z y t by ring,
   (eq_neg_of_add_eq_zero_right h).trans (CharTwo.neg_eq _)]
  linear_combination -p.eTri u z y t*c
 ·have h:=p.pencil_relation u z y t
  rw[show p.r₀*(u0*p.fTri u z y t+v*p.eTri u z y t)=
   v*(p.r₀*p.eTri u z y t)+u0*p.r₀*p.fTri u z y t by ring,
   (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq _)]
  linear_combination -p.fTri u z y t*c
theorem tri_hit (z y t:K) {B:K[X]}
  (e:p.eTri u z y t=p.r₁*B) (b:p.fTri u z y t=p.r₀*B):
  f.H∣ p.g*(p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t)+B*p.L:=by
 convert dvd_mul_of_dvd_right p.hit B using 1
 have h:p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t =
   p.eTri u z y t*f.Y0+p.fTri u z y t*f.Y1:=by
  unfold msg eTri fTri x
  ring
 rw[h,e,b]
 ring
theorem tri_degree (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0)) {B:K[X]}
  (e:p.eTri u z y t=p.r₁*B) (b:p.fTri u z y t=p.r₀*B):
  (p.rTri z y t*(f.H*(A*B)*p.L).derivative).natDegree<2*f.H.natDegree:=by
 have hd:=f.hd
 by_cases n:B=0
 ·rw[n,mul_zero,mul_zero,zero_mul,map_zero,mul_zero,natDegree_zero]
  omega
 let k:=max (max (p.smw u z y t).natDegree (p.smw u y t z).natDegree) (p.smw u t z y).natDegree
 have ed:(p.eTri u z y t).natDegree≤ k:=
  (natDegree_add_le _ _).trans (max_le_max (natDegree_add_le _ _) (le_refl _))
 have xd (a:K) (W:K[X]):(x q a*W).natDegree≤ W.natDegree:=by
  apply natDegree_mul_le.trans
  rw[x,natDegree_C,zero_add]
 have fd:(p.fTri u z y t).natDegree≤ k:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans
   (max_le_max (xd _ _) (xd _ _))) (xd _ _))
 have rd (a:K) (ha:p.Good a):(p.r a).natDegree+B.natDegree≤ k:=by
  rw[←natDegree_mul ha.rn n,Pencil.r,add_mul,mul_assoc,←e,←b]
  exact (natDegree_add_le _ _).trans (max_le fd ((xd _ _).trans ed))
 have td:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add (natDegree_mul_le (p:=(p.r z)^2) (q:=(p.r y)^2))
    (le_refl ((p.r t)^2).natDegree))) ((natDegree_derivative_le (f.H*(A*B)*p.L)).trans
    ((Nat.sub_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) natDegree_mul_le)) (le_refl _))))))
 rw[natDegree_pow,natDegree_pow,natDegree_pow] at td
 apply lt_of_le_of_lt td
 have rem {a:K} (ha:p.Good a) (ea:j.h a=A*u a) (ca:IsCoprime (u a) (Ndom*p.q0)):
    p.L.natDegree+A.natDegree+(u a).natDegree+(p.r a).natDegree+641020≤f.H.natDegree ∧
    (u a).natDegree+3*(p.r a).natDegree≤297489:=by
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
theorem tri_eq (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+675925≤2*f.H.natDegree) (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0)) {B:K[X]}
  (e:p.eTri u z y t=p.r₁*B) (b:p.fTri u z y t=p.r₀*B):
  p.smwt u y t*r.M1 z+p.smwt u t z*r.M1 y+p.smwt u z y*r.M1 t+
  p.rTri z y t*(f.H*(A*B)*p.L).derivative=0:=by
 let R:=p.rTri z y t
 let m:=p.smw u z y t*f.msg z+p.smw u y t z*f.msg y+p.smw u t z y*f.msg t
 have v:=hsq (f:=f) _ (A*R) (p.tri_hit u z y t e b)
 have f1:f.H*(A*R)*(p.g*m+B*p.L)=p.smwt u y t*(f.H*f.b z*f.msg z)+
   p.smwt u t z*(f.H*f.b y*f.msg y)+p.smwt u z y*(f.H*f.b t*f.msg t)+R*(f.H*(A*B)*p.L):=by
  rw[p.br z hz.mem,p.br y hy.mem,p.br t ht.mem,ez,ey,et]
  unfold smwt R m smw rTri
  ring
 change f.H^2∣(f.H*(A*R)*(p.g*m+B*p.L)).derivative at v
 have rf:R.derivative=0:=p.rTriFlat _ _ _
 rw[f1,derivative_add,derivative_add,derivative_add,
   derivative_mul (f:=p.smwt u y t),derivative_mul (f:=p.smwt u t z),derivative_mul (f:=p.smwt u z y),
   p.smwtflat,p.smwtflat,p.smwtflat,derivative_mul (f:=R),rf] at v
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
  omega
 have h (u v:K[X]) (hu:u.natDegree<2*f.H.natDegree) (hv:v.natDegree<2*f.H.natDegree):
   (u+v).natDegree<2*f.H.natDegree:=lt_of_le_of_lt (natDegree_add_le u v) (max_lt hu hv)
 exact (not_lt_of_ge d2) (h _ _ (h _ _ (h _ _ (step hy ht hz ey et cy ct) (step ht hz hy et ez ct cz))
   (step hz hy ht ez ey cz cy)) (p.tri_degree u z y t hz hy ht ez ey et cz cy ct e b))
theorem tri_dvd (r:f.Rich) (md:∀c∈S,(r.M1 c).natDegree+675925≤2*f.H.natDegree) (z y t:K) (hz:p.Good z) (hy:p.Good y) (ht:p.Good t)
  (ez:j.h z=A*u z) (ey:j.h y=A*u y) (et:j.h t=A*u t)
  (cz:IsCoprime (u z) (Ndom*p.q0)) (cy:IsCoprime (u y) (Ndom*p.q0)) (ct:IsCoprime (u t) (Ndom*p.q0))
  (cop:IsCoprime (p.r z) (p.smwt u y t)):(p.r z)^2∣r.M1 z:=by
 obtain ⟨B,e,b⟩:=p.tri_b u z y t
 have eq:=p.tri_eq u r md z y t hz hy ht ez ey et cz cy ct e b
 rw[add_assoc,add_assoc] at eq
 apply cop.pow_left.dvd_of_dvd_mul_left
 rw[(eq_neg_of_add_eq_zero_left eq).trans (CharTwo.neg_eq _)]
 exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _))
end
section
theorem select_generic (hq:q=1∨q=2) (U:Finset K):
  ∃V⊆U,U.card≤ V.card+1∧∀ z∈V,∀ y∈V,(p.r z).natDegree=(p.r y).natDegree:=by
 rcases U.eq_empty_or_nonempty with h|h
 ·exact ⟨U,Finset.Subset.rfl,by omega,by simp[h]⟩
 obtain ⟨v,hv,m⟩:=Finset.exists_min_image U (fun z=> (p.r z).natDegree) h
 refine ⟨U.erase v,Finset.erase_subset _ _,?_,?_⟩
 ·rw[Finset.card_erase_of_mem hv];omega
 have cap (z:K) (hz:z∈U.erase v) (y:K):(p.r y).natDegree≤(p.r z).natDegree:=by
  obtain ⟨n,w⟩:=Finset.mem_erase.mp hz
  have unit:IsUnit (x q z-x q v):=by
   have e:(x q z-x q v)^2=zc47 q z-zc47 q v:=by
    rw[sub_eq_add_neg,CharTwo.neg_eq,sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2]
    rfl
   have u:=zc47_unit hq n
   rw[←e,sq] at u
   exact isUnit_of_mul_isUnit_left u
  have d:p.r₁.natDegree≤(p.r z).natDegree:=by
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
  rwa [x,x,←map_sub,natDegree_C,zero_add]
 exact fun z hz y hy=> le_antisymm (cap y hy z) (cap z hz y)
end
section
structure Strip (z y:K) where
 B:K[X]
 u:K→K[X]
 bn:B≠0
 ez:j.h z=B*u z
 ey:j.h y=B*u y
 rz:(u z).natDegree+2*(p.r z).natDegree≤198326
 ry:(u y).natDegree+2*(p.r y).natDegree≤198326
 nz:100*(u z).natDegree≤7808000+69*f.low51
 ny:100*(u y).natDegree≤7808000+69*f.low51
 cop:IsCoprime (p.r z) B
structure FlatFamily where
 U:Finset K
 size:52000000≤ U.card
 loss:S.card≤ U.card+500000000
 good: ∀z∈U,p.Good z
 same: ∀z∈U,∀y∈U,(p.r z).natDegree=(p.r y).natDegree
 flat: ∀z∈U,∀y∈U,p.d z y=0
 strip:∀z∈U,∀y∈U,Nonempty (p.Strip z y)
theorem flatFamily (hard:f.Hard) (pa:Span47.Param47 S 84 f.a) (hq:q=1∨q=2) (sz:1000000000≤ S.card):
  Nonempty p.FlatFamily:=by
 obtain ⟨U,szU,good⟩:=p.good_many hard hq (by omega)
 obtain ⟨V₀,sub₀,szV₀,same₀⟩:=p.select_generic hq U
 have qd:p.q0.natDegree≤_:=((natDegree_derivative_le (j.A*f.H*p.g)).trans (Nat.sub_le _ _)).trans
   (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add j.ad f.hu)) p.gd))
 have cap:=(natDegree_mul_le (p:=Ndom) (q:=p.q0)).trans (Nat.add_le_add locator_degree.le qd)
 obtain ⟨V₁,sub₁,szV₁,B,m,bn,all⟩:=select60 j pa _ (mul_ne_zero ndomN p.qn) V₀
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
 have g: ∀ z∈V,p.Good z:=fun z hz=> good z (sub hz)
 have strips (z:K) (hz:z∈V) (y:K) (hy:y∈V):Nonempty (p.Strip z y):=
  ⟨B,m,bn,(keys z hz).1,(keys y hy).1,
   (g z hz).rem60 _ _ (keys z hz).1 (keys z hz).2,
   (g y hy).rem60 _ _ (keys y hy).1 (keys y hy).2,
   (p.net65 hard (g z hz) B _ (keys z hz).1 (keys z hz).2).2,
   (p.net65 hard (g y hy) B _ (keys y hy).1 (keys y hy).2).2,cb z hz⟩
 by_cases flat: ∀z∈V,∀y∈V,p.d z y=0
 ·exact ⟨V,by omega,by omega,g,same,flat,strips⟩
 push Not at flat
 obtain ⟨y,hy,t,ht,n⟩:=flat
 obtain ⟨ey,cy⟩:=keys y hy
 obtain ⟨et,ct⟩:=keys t ht
 rw[p.smd_eq m ey et] at n
 have e:p.smwt m y t≠0:=mul_ne_zero (mul_ne_zero
   (pow_ne_zero _ (g _ hy).rn) (pow_ne_zero _ (g _ ht).rn)) (right_ne_zero_of_mul n)
 obtain ⟨W,sub',szW,cp⟩:=p.clean hq V _ e
 have:=p.smwtd m (g _ hy) (g _ ht) ey et cy ct
 refine ⟨W,by omega,by omega,fun z hz=> g z (sub' hz),
  fun z hz w hw=> same z (sub' hz) w (sub' hw),?_,fun z hz w hw=>strips z (sub' hz) w (sub' hw)⟩
 have ⟨_,_,rich,rt⟩:=hard
 have md (c:K) (hc:c∈S):(rich.M1 c).natDegree+675925≤2*f.H.natDegree:=by
  obtain ⟨_,D,s,_,_,_,h,cap,_,_,m,_⟩:=rt c hc
  have hh:f.H.natDegree+(D.n0+D.n1)=2097152:=by
   rw[h,loc_deg,nativeHighSites_card]
   have:=D.n_sum_eq_N
   unfold N at *
   omega
  rw[m]
  have d1:=D.two_mul_natDegree_Pj_le 1
  have cc:=cap.2.1
  have co:=cap.1
  unfold cost at cc co
  norm_num[Mi,natDegree_comp_X_sq,wY] at d1 cc co ⊢
  omega
 have kept (z:K) (hz:z∈W):Nonempty (p.Kept z):=
  p.keep rich md z (g _ (sub' hz)) (p.tri_dvd m rich md z y t (g _ (sub' hz)) (g _ hy) (g _ ht)
    (keys _ (sub' hz)).1 ey et (keys _ (sub' hz)).2 cy ct (cp _ hz))
 intro z hz w hw
 obtain ⟨a⟩:=kept z hz
 obtain ⟨b⟩:=kept w hw
 have eq:=same _ (sub' hz) _ (sub' hw)
 rcases le_total (j.h w).natDegree (j.h z).natDegree with le|le
 ·exact p.pair_kill hard a b eq le B (m z) (m w) (keys _ (sub' hz)).1 (keys _ (sub' hw)).1
   (keys _ (sub' hz)).2
 rw[d,mul_comm]
 exact p.pair_kill hard b a eq.symm le B (m w) (m z) (keys _ (sub' hw)).1 (keys _ (sub' hz)).1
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
 obtain ⟨u,t,V,un,cop,hg,hl⟩:=Span47.split_pair (B:=p.L) (Or.inl p.gn)
 have tn:t≠0:=right_ne_zero_of_mul (hg ▸ p.gn:u*t≠0)
 have gv:p.g*V=p.L*t:=by rw[hg,hl];ring
 have tp:t^2*j.P=p.g*V^2:=by
  apply mul_left_cancel₀ p.gn
  rw[show p.g*(t^2*j.P)=p.g*j.P*t^2 by ring,p.lp,←mul_pow,←gv,mul_pow]
  ring
 refine ⟨t,V,tn,cop,gv,tp,?_⟩
 apply (show IsCoprime (t^4) (V^4) from cop.pow).dvd_of_dvd_mul_right
 apply (mul_dvd_mul_iff_left (pow_ne_zero 2 p.gn)).mp
 have h:=j.polar
 rw[p.e0,p.e1] at h
 refine ⟨-(p.r₁^4*j.C₀+p.r₀^4*j.C₁+f.H*p.r₀^2*p.r₁^2*j.P),?_⟩
 have e:=congrArg (fun x:K[X]=> x^2) tp
 change (t^2*j.P)^2=(p.g*V^2)^2 at e
 linear_combination t^4*h-j.A*e
theorem core_factor {F:Type*} [Field F] {a b:F[X]} (x:b∣a) (y:b∣a.derivative):
  b∣core47 a:=EuclideanDomain.dvd_gcd x y
theorem core_dvd {F:Type*} [Field F] (a:F[X]):core47 a∣a:=
  EuclideanDomain.gcd_dvd_left _ _
def pi (z:K):=core47 (f.a z)
theorem hfund53 (wide:f.Wider) {z:K} (hz:p.Good z):
  (pi (f:=f) z).natDegree+f.low51≤96800 ∧
  2*(j.h z).natDegree+2*(p.r z).natDegree+3*(pi (f:=f) z).natDegree≤642964:=by
 have:=deggcd47 _ (f.an z hz.mem)
 have:=wide z hz.mem
 apply hz.fund53<;>unfold pi<;>omega
theorem pi_degree (wide:f.Wider) {z:K} (hz:p.Good z):(pi (f:=f) z).natDegree≤96800:=by
 have:=(p.hfund53 wide hz).1
 omega
theorem pi_short (wide:f.Wider) {z:K} (hz:p.Good z):(pi (f:=f) z).natDegree+f.low51≤96800:=
 (p.hfund53 wide hz).1
theorem low_sum51:f.H.natDegree+f.low51=2097152:=by
 have:=f.hu
 unfold low51
 omega
namespace Reduced
variable {p} (v:p.Reduced)
def u (z y:K):=(x q z+x q y)*v.V
theorem gu (z y:K):p.g*v.u z y=v.t*p.ofs z y:=by
 unfold u ofs
 rw[mul_left_comm,v.gv]
 ring
theorem td4 {z:K} (hz:p.Good z):4*v.t.natDegree≤(pi (f:=f) z).natDegree:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=core_dvd _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=natDegree_le_of_dvd (core_factor a b) n
 rw[natDegree_pow] at d
 exact d
theorem td (wide:f.Wider) {z:K} (hz:p.Good z):v.t.natDegree≤24850:=by
 have a:v.t^4∣f.a z:=by rw[j.ea _ hz.mem];exact dvd_mul_of_dvd_right v.at4 _
 have b:v.t^4∣(f.a z).derivative:=by
  obtain ⟨q0,eq⟩:=a
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have n:pi (f:=f) z≠0:=by
  intro h
  have d:pi (f:=f) z∣f.a z:=core_dvd _
  rw[h] at d
  exact f.an z hz.mem (zero_dvd_iff.mp d)
 have d:=(natDegree_le_of_dvd (core_factor a b) n).trans
  (p.pi_degree wide hz)
 rw[natDegree_pow] at d
 omega
theorem pair_p (z y:K):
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
 have e:=congrArg (fun x:K[X]=> x^2) v.tp
 change (v.t^2*j.P)^2=(p.g*v.V^2)^2 at e
 unfold u
 linear_combination v.t^4*pair_p (p:=p) z y-j.A*(x q z+x q y)^4*e -
  f.H*p.g^2*p.r z^2*p.r y^2*v.t^2*(x q z+x q y)^2*v.tp
end Reduced
end
namespace Reduced
variable {p} (v:p.Reduced)
def eta (z y:K):=v.t*(p.r y*f.msg z+p.r z*f.msg y)+v.u z y
theorem eta2 (z y:K):f.H^2∣p.g*v.eta z y^2:=by
 have e:p.r y*f.msg z+p.r z*f.msg y =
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
 rw[←pow_succ' _ 2] at b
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
theorem con_mul (w:f.Rich) (z:K) (P Q l:K[X]):
  p.con w z (l*P) (l*Q)=l^6*p.con w z P Q:=by
 have e:(l^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
 rw[con,con,show p.form z (l*P) (l*Q)=l^4*p.form z P Q by unfold form;ring,
  show j.h z*(l*Q)*(l*P)*(l^4*p.form z P Q)=l^6*(j.h z*Q*P*p.form z P Q) by ring,
  derivative_mul (f:=l^6),e,zero_mul,zero_add]
 ring
theorem con_hit (w:f.Rich) (z:K) (hz:z∈S) (P Q:K[X])
  (hit:f.H∣P+Q*f.msg z):f.H^4∣p.con w z P Q:=by
 let a:=Q*f.a z
 let b:=Q^3*(f.H*f.b z)
 let c:=Q^5*f.c z
 have e:a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c =
   Q^5*(f.c z+f.a z*(f.Y0+C (z^q)*f.Y1)^4+f.H*f.b z*(f.Y0+C (z^q)*f.Y1)^2):=by
  unfold a b c msg
  ring
 have f1:f.H^3∣a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c:=by
  rw[e];exact dvd_mul_of_dvd_right (f.fit z hz) _
 have mid:f.H∣b:=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
 have small:f.H^2∣Q^4*w.M1 z+(b*(Q*f.msg z)).derivative:=by
  rw[show b*(Q*f.msg z)=Q^4*(f.H*f.b z*f.msg z) by unfold b;ring,derivative_mul,
    derivative_fourth,zero_mul,zero_add,←mul_add]
  exact dvd_mul_of_dvd_right (w.m1 z hz) _
 have big:f.H^4∣Q^6*w.M0 z+Q^4*w.M1 z*(Q*f.msg z)^2+Q^2*w.M2 z*(Q*f.msg z)^4+
   ((a*(Q*f.msg z)^4+b*(Q*f.msg z)^2+c)*(Q*f.msg z)).derivative:=by
  have d:(Q^6).derivative=0:=by rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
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
theorem form_pull (z y:K) (P Q:K[X]):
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
def gStrip (w:f.Rich) (z y:K) (s:p.Strip z y):=
 (s.u z)^2*(p.r z)^4*w.M1 y+p.smxh s.u z*p.smxh s.u y*(p.r y)^2*w.M1 z+
 (s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative
theorem cg_div (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (flat:p.smd s.u z y=0):f.H^2∣p.gStrip w z y s:=by
 let m:=(s.u z)^2*(p.r z)^4
 let n:=p.smxh s.u z*p.smxh s.u y*(p.r y)^2
 let u:=(s.u z)^2*(p.r z)^2*(p.r y)^2
 have mf:m.derivative=0:=by simp[m,derivative_mul,derivative_square,derivative_fourth]
 have nf:n.derivative=0:=by
  unfold n
  rw[derivative_mul,show (p.smxh s.u z*p.smxh s.u y).derivative=0 from flat,derivative_square]
  ring
 have uf:u.derivative=0:=by simp[u,derivative_mul,derivative_square]
 have v:=hsq (f:=f) _ (u*j.h y*p.r z) (p.ofs_hit z y)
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
 rw[p.smd_eq s.u s.ez s.ey] at flat
 exact (mul_eq_zero.mp flat).resolve_left (pow_ne_zero _ s.bn)
theorem cg_short (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.gStrip w z y s=0:=by
 by_contra n
 have d:=natDegree_le_of_dvd (p.cg_div w z y s hz hy (s.flat flat)) n
 rw[natDegree_pow] at d
 have a:=s.rz
 have b:=s.ry
 have md:((s.u z)^2*(p.r z)^4*w.M1 y).natDegree≤3900000:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le (w.md1 y hy.mem))).trans
  rw[natDegree_pow,natDegree_pow]
  omega
 have nd:(p.smxh s.u z*p.smxh s.u y*(p.r y)^2*w.M1 z).natDegree≤3900000:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
     (natDegree_mul_le (p:=s.u z) (q:=p.r z)) (natDegree_mul_le (p:=s.u y) (q:=p.r y)))) (le_refl _)))
    (w.md1 z hz.mem))).trans
  rw[natDegree_pow]
  omega
 have gd:(f.H*j.h y*p.r z*p.ofs z y).natDegree≤3502955:=by
  have k:(f.H*j.h y*p.r z*p.ofs z y).natDegree≤_:=
   natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
    (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add f.hu (le_refl _)))
     (le_refl _))) (p.ofs_deg z y))
  have:=p.Ld hy
  omega
 have ud:((s.u z)^2*(p.r z)^2*(p.r y)^2*(f.H*j.h y*p.r z*p.ofs z y).derivative).natDegree≤3900000:=by
  apply (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) ((natDegree_derivative_le _).trans
   (Nat.sub_le _ _)))).trans
  rw[natDegree_pow,natDegree_pow,natDegree_pow]
  omega
 have x:(p.gStrip w z y s).natDegree≤3900000:=
  (natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max md nd)) ud)
 have:=f.hd
 omega
theorem cg_eq (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):p.cG w z y=0:=by
 have e:=p.cg_short w z y s hz hy same flat
 unfold cG xh
 rw[s.ez,s.ey]
 unfold gStrip smxh at e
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
theorem scaleA (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cA w z y=s.B^2*v.nA w z y s:=by
 unfold cA nA xh smxh
 rw[s.ez,s.ey]
 ring
theorem scaleE (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cE w z y=s.B^2*v.nE w z y s:=by
 unfold cE nE xh smxh
 rw[s.ez,s.ey]
 ring
theorem scaleD (w:f.Rich) (z y:K) (s:p.Strip z y):
 v.cD w z y=s.B^2*v.nD w z y s:=by
 rw[cD,nD,v.scaleE w _ _ s,mul_left_comm]
theorem sixth (x:K[X]):(x^6).derivative=0:=by
 rw[show (6:ℕ)=3*2 from rfl,pow_mul,derivative_square]
theorem flatA (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
  (flat:p.d z y=0):(v.cA w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cA,derivative_add,derivative_mul,derivative_twice_zero,derivative_square,
  derivative_fourth,sixth,w.flat0 y hy.mem,w.flat0 z hz.mem,w.flat1 y hy.mem,
  w.flat2 y hy.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination p.r y^4*v.t^4*j.h z^2*(v.pc z y).derivative*(j.Pz z).derivative*CharTwo.two_eq_zero (R:=K[X])
theorem flatE (w:f.Rich) (z y:K) (hz:p.Good z) (hy:p.Good y)
  (flat:p.d z y=0):(v.cE w z y).derivative=0:=by
 change (p.xh z*p.xh y).derivative=0 at flat
 simp only[cE,derivative_add,derivative_mul,derivative_twice_zero,derivative_square,
  w.flat2 y hy.mem,w.flat2 z hz.mem,zero_mul,mul_zero,zero_add,add_zero]
 rw[derivative_mul] at flat
 rw[flat]
 linear_combination j.h z^2*(v.pc z y).derivative*j.A.derivative*CharTwo.two_eq_zero (R:=K[X])
theorem derivative_pull (z y:K) (flat:p.d z y=0) (P Q:K[X]):
  j.h z^2*(j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*
   p.form y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)).derivative=
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative+
   j.h z^2*p.r y^4*v.t^4*Q^2*(v.pc z y*p.form z P Q).derivative:=by
 let m:=p.xh z*p.xh y*p.r y^4*v.t^6
 let n:=j.h z^2*p.r y^4*v.t^4*Q^2
 have mf:m.derivative=0:=by
  rw[show m=(p.xh z*p.xh y)*p.r y^4*v.t^6 from rfl,
   derivative_mul,derivative_mul,show (p.xh z*p.xh y).derivative=0 from flat,
   derivative_fourth,sixth]
  ring
 have nf:n.derivative=0:=by simp[n,derivative_mul,derivative_fourth,derivative_square]
 rw[v.form_pull]
 let Z0:=j.h y*(p.r z*v.t*Q)*(p.r y*v.t*P+v.u z y*Q)*(p.r y^4*v.t^4*p.form z P Q)
 have e:j.h z^2*Z0=m*(j.h z*Q*P*p.form z P Q)+n*(v.pc z y*p.form z P Q):=by
  unfold Z0 m n pc xh
  ring
 have d:=congrArg derivative e
 rw[derivative_mul (f:=j.h z^2),derivative_square,derivative_add,derivative_mul (f:=m),
   derivative_mul (f:=n),mf,nf,zero_mul,zero_add,zero_mul,zero_add,zero_mul,zero_add] at d
 exact d
end
section
theorem pc_pull (z y:K) (P Q:K[X]):
  (v.pc z y*p.form z P Q).derivative =
   (v.pc z y*j.A).derivative*P^4+(p.r z)^2*P^2*Q^2*v.t^2*
   (f.H*j.h y*p.r z*p.ofs z y).derivative+(v.pc z y*j.Pz z).derivative*Q^4:=by
 have b:v.pc z y*(f.H*p.g*p.r z^2*P^2*Q^2)=
   (p.r z^2*P^2*Q^2*v.t^2)*(f.H*j.h y*p.r z*p.ofs z y):=by
  unfold pc
  linear_combination j.h y*p.r z^3*v.t*P^2*Q^2*f.H*v.gu z y
 have flat:(p.r z^2*P^2*Q^2*v.t^2).derivative=0:=by
  simp[derivative_mul,derivative_square]
 rw[form,mul_add,mul_add,b,←mul_assoc (v.pc z y) j.A,
   ←mul_assoc (v.pc z y) (j.Pz z),derivative_add,derivative_add,
   derivative_mul (g:=P^4),derivative_mul (g:=Q^4),
   derivative_mul (f:=p.r z^2*P^2*Q^2*v.t^2),flat,derivative_fourth,derivative_fourth]
 ring
theorem pull (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) (P Q:K[X]):
 j.h z^2*p.con w y (p.r y*v.t*P+v.u z y*Q) (p.r z*v.t*Q)+
  p.xh z*p.xh y*p.r y^4*v.t^6*p.con w z P Q =
  v.cA w z y*Q^6+v.cD w z y*P^4*Q^2:=by
 have d:=v.derivative_pull z y flat P Q
 rw[v.pc_pull] at d
 have e:=p.cg_eq w z y s hz hy same flat
 unfold cG at e
 unfold con cA cD cE
 rw[show p.xh z^2=(j.h z)^2*(p.r z)^2 by rw[xh,mul_pow]]
 rw[show (4:ℕ)=2^2 from rfl,add_pow_char_pow (p.r y*v.t*P) _ 2 2,
   add_pow_char (p.r y*v.t*P) _ 2]
 linear_combination d+v.t^6*p.r y^2*P^2*Q^4*e+
  p.xh z*p.xh y*p.r y^4*v.t^6*(j.h z*Q*P*p.form z P Q).derivative*
  CharTwo.two_eq_zero (R:=K[X])
theorem eta_half (z y:K) (hz:p.Good z) {a:K[X]}
  (eq:pi (f:=f) z=a^2):f.H∣a*v.eta z y:=by
 have b:f.H^2∣f.a z*(v.eta z y^2)^2:=by
  rw[j.ea _ hz.mem,mul_assoc,←pow_mul]
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide:2≤3)).trans (v.eta3 z y)) _
 have c:=core47_square eq.symm b
 apply (f.hs.dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[mul_pow]
 exact c.trans (mul_dvd_mul (dvd_pow_self _ (by decide:2≠0)) dvd_rfl)
theorem pull_hit (w:f.Rich) (z y:K) (s:p.Strip z y) (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0):
  f.H^4∣(pi (f:=f) z)^4*(v.nA w z y s+v.nD w z y s*(f.msg z)^4):=by
 obtain ⟨a,eq⟩:=(derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))
 let P:=p.r y*v.t*f.msg z+v.u z y
 let Q:=p.r z*v.t
 have h:f.H∣a*P+(a*Q)*f.msg y:=by
  convert v.eta_half z y hz eq using 1
  unfold P Q eta
  ring
 have h1:=p.con_hit w y hy.mem (a*P) (a*Q) h
 rw[p.con_mul] at h1
 have h2':f.H^4∣p.con w z (f.msg z) 1:=
  p.con_hit w z hz.mem _ _ (by rw[one_mul,CharTwo.add_self_eq_zero];exact dvd_zero _)
 have e:=v.pull w z y s hz hy same flat (f.msg z) 1
 simp only[one_pow,mul_one] at e
 rw[v.scaleA w _ _ s,v.scaleD w _ _ s,mul_assoc (s.B^2),←mul_add,
   xh,xh,s.ez,s.ey] at e
 have en:(s.u z)^2*p.con w y P Q+
   p.smxh s.u z*p.smxh s.u y*p.r y^4*v.t^6*p.con w z (f.msg z) 1=
   v.nA w z y s+v.nD w z y s*(f.msg z)^4:=by
  apply mul_left_cancel₀ (pow_ne_zero 2 s.bn)
  unfold P Q smxh
  linear_combination e
 rw[←en,mul_add]
 apply dvd_add
 ·rw[mul_left_comm]
  apply dvd_mul_of_dvd_right
  rw[pi,eq,←pow_mul]
  exact h1.trans (mul_dvd_mul (pow_dvd_pow a (by decide:6≤2*4)) dvd_rfl)
 exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2' _) _
end
end Reduced
end
end Pencil
end LinearJet
end
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitLinScale60

section UnitGroupOfFourthLinearEquiv47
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
set_option maxHeartbeats 900000
namespace Family47
open Matrix
variable {S:Finset K} {q:ℕ} (f:Family47 S q)
noncomputable section
namespace LinearJet
variable {f} (j:f.LinearJet)
def saving66 (z:K) := (j.A.natDegree+(j.h z).natDegree+f.low51+1-300000)/2
theorem saving66_spec (z:K) (h:j.A.natDegree+(j.h z).natDegree+f.low51≤357229):
 j.saving66 z≤28615 ∧ j.A.natDegree+(j.h z).natDegree+f.low51≤300000+2*j.saving66 z ∧
 (j.saving66 z=0 ∨ 2*j.saving66 z+299999≤j.A.natDegree+(j.h z).natDegree+f.low51):=by
 unfold saving66
 omega
namespace Pencil
variable {j} (p:j.Pencil)
section
def hcap (z:K):=min (min 220287 (198326-2*(p.r z).natDegree)) (78080+f.low51)
theorem cap1 (z:K):p.hcap z≤220287:=(min_le_left _ _).trans (min_le_left _ _)
theorem cap2 {z:K} (hz:p.Good z):p.hcap z+2*(p.r z).natDegree≤198326:=by
 have:=hz.rg
 unfold hcap
 omega
theorem cap3 (z:K):p.hcap z≤78080+f.low51:=min_le_right _ _
theorem cap {z y:K} (s:p.Strip z y) (hz:p.Good z):
  (s.u z).natDegree≤ p.hcap z∧(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
 have n:=j.hn z hz.mem
 rw[s.ez] at n
 have a:(j.h z).natDegree=s.B.natDegree+(s.u z).natDegree:=by
  rw[s.ez,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hz.hw
 have:=hz.joint53
 have:=low_sum51 (f:=f)
 have:=s.rz
 have:=s.nz
 unfold hcap
 omega
theorem cap_y {z y:K} (s:p.Strip z y) (hy:p.Good y) (same:(p.r z).natDegree=(p.r y).natDegree):
  (s.u y).natDegree≤ p.hcap z∧(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
 have n:=j.hn y hy.mem
 rw[s.ey] at n
 have a:(j.h y).natDegree=s.B.natDegree+(s.u y).natDegree:=by
  rw[s.ey,natDegree_mul s.bn (right_ne_zero_of_mul n)]
 have:=hy.hw
 have:=hy.joint53
 have:=low_sum51 (f:=f)
 have:=s.ry
 have:=s.ny
 unfold hcap
 omega
theorem a_upper {z:K} (hz:p.Good z):
  j.A.natDegree+(j.h z).natDegree+f.low51≤357229:=by
 have e:=hz.aa51
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an,add_comm] at e
 omega
theorem a_lower (wide:f.Wider) {z:K} (hz:p.Good z):
  202185≤ j.A.natDegree+(j.h z).natDegree:=by
 have d:=Twin.deggcd47 _ (f.an z hz.mem)
 rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
 have e:=wide z hz.mem
 rw[j.ea _ hz.mem] at e
 omega
theorem c_upper {z:K} (hz:p.Good z):
  (j.Pz z).natDegree+(j.h z).natDegree+f.low51≤4551529:=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have:=hz.hw
  have:=low_sum51 (f:=f)
  omega
 have e:=hz.cc51
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
   natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 omega
theorem c_joint70 {z:K} (hz:p.Good z):
  (j.Pz z).natDegree+(j.h z).natDegree+2*f.low51+(pi (f:=f) z).natDegree≤4608360:=by
 by_cases n:j.Pz z=0
 ·rw[n,natDegree_zero]
  have hi:=hz.hw
  have lo:=low_sum51 (f:=f)
  have pc:=Twin.deggcd47 _ (f.an z hz.mem)
  have aa:=hz.aa51
  unfold pi
  omega
 have e:=hz.cc70
 rw[show f.c z=j.h z*j.Pz z from j.ec _ hz.mem,
   natDegree_mul (j.hn z hz.mem) n,add_comm] at e
 unfold pi; omega
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
theorem joint50 (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree≤(j.h y).natDegree):
  2*(v.u z y).natDegree+(pi (f:=f) z).natDegree+f.low51+j.saving66 z≤2*v.t.natDegree+2*(p.r z).natDegree+2223072:=by
 have:=p.pi_short wide hz
 have s66:=j.saving66_spec z (p.a_upper hz)
 have π:(pi (f:=f) z).natDegree+202185≤ j.A.natDegree+(j.h z).natDegree:=by
  have d:=Twin.deggcd47 _ (f.an z hz.mem)
  have b:=wide z hz.mem
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  rw[j.ea _ hz.mem] at b
  unfold pi
  rw[j.ea _ hz.mem]
  omega
 have bg:(j.h z).natDegree+p.g.natDegree+2*(p.r z).natDegree+(pi (f:=f) z).natDegree+j.saving66 z≤
   116388+j.A.natDegree+(j.h z).natDegree:=by
  have d:=Twin.deggcd47 _ (f.an z hz.mem)
  rw[j.ea _ hz.mem,natDegree_mul (j.hn z hz.mem) j.an] at d
  have b:=wide z hz.mem
  have r:=hz.bg53
  have sp:=j.saving66_spec z (p.a_upper hz)
  have ps69:=p.pi_short wide hz
  rw[j.ea _ hz.mem] at b r
  unfold pi at ps69 ⊢
  rw[j.ea _ hz.mem] at ps69 ⊢
  omega
 by_cases n:v.u z y=0
 ·rw[n,natDegree_zero];omega
 have d:j.A*(v.u z y)^4 =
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
 rw[←d,natDegree_mul j.an (pow_ne_zero _ n)] at g
 simp only[natDegree_pow] at g
 have:=p.a_lower wide hz
 have:=p.a_lower wide hy
 have:=p.c_upper hz
 have:=p.c_upper hy
 have:=p.c_joint70 hz
 have:=p.c_joint70 hy
 have:=f.hu
 have:=hz.bg
 have:=low_sum51 (f:=f)
 omega
end Reduced
end
section
open Twin
namespace Reduced
variable {p} (v:p.Reduced)
theorem pcd (z y:K):(v.pc z y).natDegree≤(j.h y).natDegree+(p.r z).natDegree+
   v.t.natDegree+(v.u z y).natDegree:=
 natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
   (Nat.add_le_add natDegree_mul_le (le_refl _))) (le_refl _))
theorem degC (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree≤(j.h y).natDegree) (s:p.Strip z y):
  (v.nA w z y s).natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.saving66 z≤5852000+p.hcap z+(s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^6)) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (p.r y^4).natDegree))) (le_refl (v.t^6).natDegree))) (le_refl (w.M0 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^4)) (le_refl (v.t^4).natDegree))) (le_refl (v.u z y^2).natDegree))) (le_refl (w.M1 y).natDegree)))
 have d:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r z^2)) (le_refl (v.t^2).natDegree))) (le_refl (v.u z y^4).natDegree))) (le_refl (w.M2 y).natDegree)))
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=s.u z^2) (q:=p.r y^4)) (le_refl (v.t^4).natDegree))) (natDegree_derivative_le (v.pc z y*j.Pz z))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c)) d)) e))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.Pz z))
 have:=p.c_upper hz
 obtain ⟨az,_,_⟩:=w.tight54 z hz.mem
 obtain ⟨ay,by1,cy⟩:=w.tight54 y hy.mem
 change (w.M0 z).natDegree+f.low51≤5600103 at az
 change (w.M0 y).natDegree+f.low51≤5600103 at ay
 change (w.M1 y).natDegree+f.low51≤3502953 at by1
 change (w.M2 y).natDegree+f.low51≤1405803 at cy
 have sc:=(j.saving66_spec z (p.a_upper hz)).1
 have:=v.joint50 wide hz hy same ord
 have:=p.pi_short wide hz
 have:=p.cap s hz
 have:=p.cap_y s hy same
 have:(p.smxh s.u z).natDegree≤(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree≤(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=low_sum51 (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 apply (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right w0 _) _) _).trans
 omega
theorem degE (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree≤(j.h y).natDegree) (s:p.Strip z y):
  2*(v.nE w z y s).natDegree+3*f.low51+(pi (f:=f) z).natDegree≤2925945+2*p.hcap z+2*(s.u z).natDegree+
   4*(p.r z).natDegree+4*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have saved69:=j.saving66_spec z (p.a_upper hz)
 have:=p.a_upper hz
 have d0:(w.M2 z).natDegree+f.low51≤1405803:=(w.tight54 z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.low51≤1405803:=(w.tight54 y hy.mem).2.2
 have:=v.joint50 wide hz hy same ord
 have:=p.pi_short wide hz
 have:=p.cap s hz
 have:=p.cap_y s hy same
 have:(p.smxh s.u z).natDegree≤(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree≤(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=low_sum51 (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 omega
theorem degD (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree≤(j.h y).natDegree) (s:p.Strip z y):
  2*(v.nD w z y s).natDegree+3*f.low51+(pi (f:=f) z).natDegree≤2925945+2*p.hcap z+2*(s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree:=by
 have d:=v.degE w wide hz hy same ord s
 have e:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=v.t^4) (q:=p.r y^4)) (le_refl (v.nE w z y s).natDegree)))
 rw[natDegree_pow,natDegree_pow] at e
 unfold nD
 omega
theorem degE2 (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree≤(j.h y).natDegree) (s:p.Strip z y):
  (v.nE w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.low51≤1600000+p.hcap z+(s.u z).natDegree+
   2*(p.r z).natDegree+2*v.t.natDegree:=by
 have a:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z^2) (q:=v.t^2)) (le_refl (w.M2 y).natDegree)))
 have b:=(natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=p.smxh s.u z) (q:=p.smxh s.u y)) (le_refl (v.t^2).natDegree))) (le_refl (w.M2 z).natDegree)))
 have c:=(natDegree_mul_le.trans (Nat.add_le_add (le_refl (s.u z^2).natDegree) (natDegree_derivative_le (v.pc z y*j.A))))
 have w0:=((natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max a b)) c))
 have:=(natDegree_mul_le (p:=v.pc z y) (q:=j.A))
 have saved69:=j.saving66_spec z (p.a_upper hz)
 have:=p.a_upper hz
 have d0:(w.M2 z).natDegree+f.low51≤1405803:=(w.tight54 z hz.mem).2.2
 have d1:(w.M2 y).natDegree+f.low51≤1405803:=(w.tight54 y hy.mem).2.2
 have:=v.joint50 wide hz hy same ord
 have:=p.pi_short wide hz
 have:=p.cap s hz
 have:=p.cap_y s hy same
 have:(p.smxh s.u z).natDegree≤(s.u z).natDegree+(p.r z).natDegree:=natDegree_mul_le
 have:(p.smxh s.u y).natDegree≤(s.u y).natDegree+(p.r y).natDegree:=natDegree_mul_le
 have:=v.pcd z y
 have:=w.md2 y hy.mem
 have:=low_sum51 (f:=f)
 have:=f.hd
 simp only[natDegree_pow] at w0
 unfold nE
 omega
theorem degD2 (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (ord:(j.h z).natDegree≤(j.h y).natDegree) (s:p.Strip z y):
  (v.nD w z y s).natDegree+2*(pi (f:=f) z).natDegree+2*f.low51≤1600000+p.hcap z+(s.u z).natDegree+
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
theorem regular_of (z y:K) (flat:p.d z y=0) (cop:IsCoprime (p.r z) (p.xh y)):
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
theorem pc_div {z:K} (reg:p.regular z) (y:K) (s:p.Strip z y) (U:K[X]):
  p.r z∣s.u z^2*(v.pc z y*U).derivative:=by
 have reg:p.r z∣s.u z*(p.r z).derivative:=by
  unfold regular at reg
  rw[s.ez,mul_assoc] at reg
  exact s.cop.dvd_of_dvd_mul_left reg
 let V:=j.h y*v.t*v.u z y*U
 have e:v.pc z y*U=p.r z*V:=by unfold pc V;ring
 rw[e,derivative_mul,mul_add,sq,mul_assoc (s.u z),←mul_assoc (s.u z) (p.r z).derivative]
 exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left reg _) _)
   (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
theorem e_div (w:f.Rich) {z:K} (reg:p.regular z) (y:K) (s:p.Strip z y):
  p.r z∣v.nE w z y s:=by
 have e:p.r z∣p.smxh s.u z:=dvd_mul_left _ _
 exact dvd_add
  (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
   (e.trans (dvd_pow_self _ (by decide:2≠0))) _) _)
   (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _) _))
  (v.pc_div reg y s _)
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
 ord:(j.h z).natDegree≤(j.h y).natDegree
 s:p.Strip z y
 c:K[X]
 d:K[X]
 c2:v.nA w z y s=c^2
 d2:v.nD w z y s=d^2
 hit:f.H^2∣pi (f:=f) z^2*(c+d*(f.msg z)^2)
 sd:(p.r y)^2∣d
theorem ratio (w:f.Rich) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0) (ord:(j.h z).natDegree≤(j.h y).natDegree) (s:p.Strip z y):
  Nonempty (v.Ratio w z y):=by
 have a:=v.flatA w z y hz hy flat
 have b:=v.flatE w z y hz hy flat
 rw[v.scaleA w _ _ s,derivative_mul,derivative_square,zero_mul,zero_add] at a
 rw[v.scaleE w _ _ s,derivative_mul,derivative_square,zero_mul,zero_add] at b
 obtain ⟨c,ce⟩:=(derivative_eq_zero_iff_sq _).mp ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ s.bn))
 obtain ⟨e,ee⟩:=(derivative_eq_zero_iff_sq _).mp ((mul_eq_zero.mp b).resolve_left (pow_ne_zero _ s.bn))
 let d:=p.r y^2*(v.t^2*e)
 have de:v.nD w z y s=d^2:=by rw[nD,ee];unfold d;ring
 refine ⟨hz,hy,same,ord,s,c,d,ce,de,?_,dvd_mul_right _ _⟩
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:=v.pull_hit w z y s hz hy same flat
 rw[ce,de,show (f.msg z)^4=((f.msg z)^2)^2 by ring,
   ←mul_pow,←add_pow_char c (d*(f.msg z)^2) 2] at h
 rw[←pow_mul,mul_pow,←pow_mul]
 exact h
namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a:v.Ratio w z y)
theorem dc (wide:f.Wider):
  2*a.c.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51+2*j.saving66 z≤5852000+p.hcap z+(a.s.u z).natDegree+
   6*(p.r z).natDegree+6*v.t.natDegree:=by
 have b:=v.degC w wide a.hz a.hy a.same a.ord a.s
 rw[a.c2,natDegree_pow] at b
 exact b
theorem dd (wide:f.Wider):
  4*a.d.natDegree+3*f.low51+(pi (f:=f) z).natDegree≤2925945+2*p.hcap z+2*(a.s.u z).natDegree+
   12*(p.r z).natDegree+12*v.t.natDegree:=by
 have b:=v.degD w wide a.hz a.hy a.same a.ord a.s
 rw[a.d2,natDegree_pow] at b
 omega
theorem dsmall (wide:f.Wider):a.d.natDegree≤1170000:=by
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
  rw[v.scaleE w _ _ a.s,h,mul_zero]
 intro n
 exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 v.tn) (pow_ne_zero 4 a.hy.rn)) en
  (by rw[show v.t^4*p.r y^4*v.nE w z y a.s=v.nD w z y a.s from rfl,a.d2,n,zero_pow (by decide:2≠0)])
theorem cross_dvd {x:K} (b:v.Ratio w z x):
  f.H^2∣pi (f:=f) z^2*(a.c*b.d+b.c*a.d):=by
 convert dvd_sub (dvd_mul_of_dvd_left a.hit b.d) (dvd_mul_of_dvd_left b.hit a.d) using 1
 linear_combination pi (f:=f) z^2*b.c*a.d*CharTwo.two_eq_zero (R:=K[X])
end Ratio
end
namespace Ratio
variable {v} {w:f.Rich} {z y:K} (a:v.Ratio w z y)
section
private theorem charge49 {s u:K[X]} (dvd:f.H^2∣s^11*u):
  f.H^2∣s^2*u:=by
 obtain ⟨g,d,t,_,cp,eH,es⟩:=Span47.split_pair (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have cop:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact cop.mul_right cp
 have d0:d^2∣s^11*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 2).trans dvd
 have du:d^2∣u:=(show IsCoprime (d^2) (s^11) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul (pow_dvd_pow_of_dvd gs 2) du
private theorem pole49 {P t R V:K[X]} (square: ∃s:K[X],P=s^2)
  (cut:t^4∣P) (cop:IsCoprime R f.H) (hit:f.H^2∣P^2*V) (paid:R*t^3∣V):
  f.H^2*R*t^5∣P*V:=by
 obtain ⟨s,e⟩:=square
 obtain ⟨m,hm⟩:t^2∣s:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,←e];exact cut
 obtain ⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^2∣(t*m)^11*Q:=by
  apply (show IsCoprime (f.H^2) R from cop.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at hit
  convert dvd_mul_of_dvd_left hit (m^7) using 1
  ring
 obtain ⟨u,hu⟩:=charge49 h
 refine ⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^5*((t*m)^2*Q):=by ring
  _=_:=by rw[hu];ring
private theorem cA49 {x:K} (b:v.Ratio w z x) (reg:p.regular z):
  p.r z*v.t^2∣b.c^2:=by
 rw[←b.c2,nA]
 have e:p.r z∣p.smxh b.s.u z:=dvd_mul_left _ _
 have d (k:ℕ) (h:k≠0):p.r z∣b.s.u z^2*p.r z^k:=
  dvd_mul_of_dvd_right (dvd_pow_self _ h) _
 apply dvd_add
 ·apply dvd_add
  ·apply dvd_add
   ·apply dvd_add
    ·exact dvd_mul_of_dvd_left (mul_dvd_mul (d 6 (by decide)) (pow_dvd_pow _ (by decide:2≤6))) _
    exact dvd_mul_of_dvd_left (mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e _) _)
     (pow_dvd_pow _ (by decide:2≤6))) _
   exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 4 (by decide))
    (pow_dvd_pow _ (by decide:2≤4))) _) _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (mul_dvd_mul (d 2 (by decide)) dvd_rfl) _) _
 rw[show b.s.u z^2*p.r x^4*v.t^4*(v.pc z x*j.Pz z).derivative=
  (b.s.u z^2*(v.pc z x*j.Pz z).derivative*p.r x^4)*v.t^4 by ring]
 exact mul_dvd_mul (dvd_mul_of_dvd_left (v.pc_div reg x b.s _) _) (pow_dvd_pow _ (by decide:2≤4))
private theorem share49 {x:K} (b:v.Ratio w z x) (reg:p.regular z):
  p.r z*v.t^3∣a.c*b.d:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 have h:p.r z*v.t^4∣b.d^2:=by
  rw[←b.d2,nD,mul_comm (v.t^4*p.r x^4)]
  exact mul_dvd_mul (v.e_div w reg x b.s) (dvd_mul_right _ _)
 rw[mul_pow a.c,show (p.r z*v.t^3)^2=(p.r z*v.t^2)*(p.r z*v.t^4) by ring]
 exact mul_dvd_mul (cA49 a reg) h
theorem cross {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z):
  a.c*b.d=b.c*a.d:=by
 let V:=a.c*b.d+b.c*a.d
 have cut:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply core_factor d
  obtain ⟨q0,eq⟩:=d
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have d0:f.H^2*p.r z*v.t^5∣pi (f:=f) z*V:=
  pole49 ((derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))) cut a.hz.cop (a.cross_dvd b)
   (dvd_add (a.share49 b reg) (b.share49 a reg))
 have vn:V=0:=by
  by_contra n
  have d:=natDegree_le_of_dvd d0 (mul_ne_zero
    (core47_nonzero (f.an _ a.hz.mem)) n)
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
  have:=p.pi_short wide a.hz
  have:=v.td4 a.hz
  have:=low_sum51 (f:=f)
  have:=f.hd
  omega
 exact (eq_neg_of_add_eq_zero_left vn).trans (CharTwo.neg_eq _)
theorem c_dvd {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z)
  (cop:IsCoprime (p.r y) b.d):(p.r y)^2∣a.c:=by
 apply cop.pow_left.dvd_of_dvd_mul_right
 rw[a.cross b wide reg]
 exact dvd_mul_of_dvd_right a.sd _
set_option maxHeartbeats 1950000 in
theorem cd_flat (wide:f.Wider):
  (a.c*a.d).derivative=0:=by
 have deriv {A:K[X]} (d:f.H^2∣A):f.H^2∣A.derivative:=by
  obtain ⟨B,h⟩:=d
  rw[h,derivative_mul,derivative_square,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have h:=deriv
   (dvd_mul_of_dvd_left a.hit a.d)
 rw[show pi (f:=f) z^2*(a.c+a.d*f.msg z^2)*a.d=
   pi (f:=f) z^2*(a.c*a.d+(a.d*f.msg z)^2) by ring,
   derivative_mul,derivative_square,derivative_add,derivative_square,
   zero_mul,zero_add,add_zero] at h
 obtain ⟨e,eq⟩:=a.sd
 have de:a.c*a.d=p.r y^2*(a.c*e):=by rw[eq];ring
 rw[de,derivative_mul,derivative_square,zero_mul,zero_add,mul_left_comm] at h
 rw[de,derivative_mul,derivative_square,zero_mul,zero_add]
 have h1:=(a.hy.cop.symm.pow).dvd_of_dvd_mul_left h
 have h2:f.H^2∣pi (f:=f) z*(a.c*e).derivative:=by
  obtain ⟨s,hs⟩:=(derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))
  unfold pi at h1 ⊢
  rw[hs] at h1 ⊢
  apply charge49
  convert dvd_mul_of_dvd_left h1 (s^7) using 1
  ring
 by_cases n:e=0
 ·rw[n,mul_zero,map_zero,mul_zero]
 have de0:=v.degD2 w wide a.hz a.hy a.same a.ord a.s
 rw[a.d2,natDegree_pow] at de0
 rw[eq,natDegree_mul (pow_ne_zero _ a.hy.rn) n,natDegree_pow,←a.same] at de0
 suffices (a.c*e).derivative=0 by rw[this,mul_zero]
 by_contra bad
 have d:=natDegree_le_of_dvd h2 (mul_ne_zero (core47_nonzero (f.an _ a.hz.mem)) bad)
 rw[natDegree_pow] at d
 have qx:=d.trans (natDegree_mul_le.trans (Nat.add_le_add (le_refl _) ((natDegree_derivative_le _).trans
  ((Nat.sub_le _ _).trans natDegree_mul_le))))
 have:=a.dc wide
 have:=p.cap a.s a.hz
 have:=p.cap2 a.hz
 have:=v.td wide a.hz
 have:=p.pi_short wide a.hz
 have:=low_sum51 (f:=f)
 have:=f.hd
 have:=(p.hfund53 wide a.hz).2
 have:=a.hz.pay51.2
 have:=v.td4 a.hz
 have:=deggcd47 _ (f.an z a.hz.mem)
 have:=wide z a.hz.mem
 unfold pi at *
 omega
end
section
def norm:=j.A*a.c^2+f.H*j.B z*(a.c*a.d)+j.Pz z*a.d^2
theorem norm_ne (wide:f.Wider) (n:a.d≠0):a.norm≠0:=by
 intro h
 obtain ⟨B,e⟩:=(derivative_eq_zero_iff_sq _).mp (a.cd_flat wide)
 apply f.noRoot z a.hz.mem B a.d n
 rw[j.ea _ a.hz.mem,show f.b z=j.h z*j.B z from j.eb z a.hz.mem,
   show f.c z=j.h z*j.Pz z from j.ec z a.hz.mem,
   show B^4=(B^2)^2 by ring,←e]
 unfold norm at h
 linear_combination j.h z*a.d^2*h
theorem norm_h:f.H^3∣pi (f:=f) z^3*a.norm:=by
 have high:f.H^4∣pi (f:=f) z^4*(a.c^2+a.d^2*f.msg z^4):=by
  have d:=pow_dvd_pow_of_dvd a.hit 2
  rw[←pow_mul,mul_pow,←pow_mul,add_pow_char _ _ 2,mul_pow,←pow_mul] at d
  exact d
 have lower:f.H^3∣pi (f:=f) z^3*(a.c^2+a.d^2*f.msg z^4):=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:4≠0)).mp
  rw[←pow_mul,mul_pow,←pow_mul,show (3:ℕ)*4=4*3 from rfl,pow_mul,pow_mul]
  exact (pow_dvd_pow_of_dvd high 3).trans
   (by rw[mul_pow];exact mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:3≤4)))
 have mid:=mul_dvd_mul_left f.H a.hit
 rw[←pow_succ' _ 2] at mid
 have base:=j.local_eq z
 convert dvd_sub (dvd_add (dvd_mul_of_dvd_left lower j.A)
   (dvd_mul_of_dvd_left mid (pi (f:=f) z*j.B z*a.d)))
    (dvd_mul_of_dvd_left base (pi (f:=f) z^3*a.d^2)) using 1
 unfold norm
 linear_combination pi (f:=f) z^3*j.Pz z*a.d^2*CharTwo.two_eq_zero (R:=K[X])
theorem norm_s (c:(p.r y)^2∣a.c):(p.r y)^4∣a.norm:=by
 have d:=a.sd
 have cd:=mul_dvd_mul c d
 have cc:=mul_dvd_mul c c
 have dd:=mul_dvd_mul d d
 rw[←pow_add] at cd cc dd
 unfold norm
 rw[sq a.c,sq a.d]
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right cc _) (dvd_mul_of_dvd_right cd _))
   (dvd_mul_of_dvd_right dd _)
end
section
theorem norm_degree (wide:f.Wider):
  a.norm.natDegree+2*(pi (f:=f) z).natDegree+3*f.low51≤6291455+5*(p.r z).natDegree+6*v.t.natDegree:=by
 -- Retain the denominator saving in the mixed term of the norm.
 -- Keep the dependence on the saving instead of charging its maximum.
 have b:4*((j.B z).natDegree+(j.h z).natDegree)+(pi (f:=f) z).natDegree+2*f.low51≤
   1372109+2*j.saving66 z:=by
  have bg:=a.hz.bg53
  have eq:=Twin.deggcd47 _ (f.an z a.hz.mem)
  have up:=(j.saving66_spec z (p.a_upper a.hz)).2.1
  have mul:(f.a z).natDegree=(j.h z).natDegree+j.A.natDegree:=by
   rw[j.ea z a.hz.mem,natDegree_mul (j.hn z a.hz.mem) j.an]
  unfold pi
  rw[p.r2]
  have d:=natDegree_mul_le (p:=p.g) (q:=(p.r z)^2)
  rw[natDegree_pow] at d
  omega
 have ⟨us,hs⟩:=p.cap a.s a.hz
 have capr:=p.cap2 a.hz
 have capl:=p.cap3 z
 have sc:=(j.saving66_spec z (p.a_upper a.hz)).2.1
 have cc:=p.c_joint70 a.hz
 have dc:=a.dc wide
 have dd:=a.dd wide
 have tot:=low_sum51 (f:=f)
 have l:=natDegree_mul_le (p:=j.A) (q:=a.c^2)
 have m:=natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le (p:=f.H) (q:=j.B z))
   (natDegree_mul_le (p:=a.c) (q:=a.d)))
 have u:=natDegree_mul_le (p:=j.Pz z) (q:=a.d^2)
 rw[natDegree_pow] at l u
 have ps:=p.pi_short wide a.hz
 have room:2*(p.hcap z+(p.r z).natDegree)≤276406+f.low51:=by omega
 have cover:p.hcap z+(a.s.u z).natDegree+(p.r z).natDegree≤
   138203+(j.h z).natDegree+f.low51/2:=by omega
 unfold norm
 have cap:=(natDegree_add_le _ _).trans (max_le_max ((natDegree_add_le _ _).trans (max_le_max l m)) u)
 apply (Nat.add_le_add_right (Nat.add_le_add_right cap _) _).trans
 simp only [← max_add_add_right]
 apply max_le
 ·apply max_le
  ·clear * - sc dc cover
   omega
  ·clear * - b dc dd cover ps tot
   omega
 ·clear * - cc dd cover ps
  omega
private theorem norm_charge49 {s u:K[X]} (dvd:f.H^3∣s^14*u):
  f.H^3∣s^4*u:=by
 obtain ⟨g,d,t,_,cp,eH,es⟩:=Span47.split_pair (B:=s) (Or.inl f.hn)
 have gs:g∣s:=⟨t,es⟩
 have cop:IsCoprime d g:=
  isRelPrime_iff_isCoprime.mp (IsRelPrime.of_squarefree_mul (eH ▸ f.hs)).symm
 have cs:IsCoprime d s:=by rw[es];exact cop.mul_right cp
 have d0:d^3∣s^14*u:=
  (pow_dvd_pow_of_dvd (show d∣f.H by rw[eH];exact dvd_mul_left _ _) 3).trans dvd
 have du:d^3∣u:=(show IsCoprime (d^3) (s^14) from cs.pow_left.pow_right).dvd_of_dvd_mul_left d0
 rw[eH,mul_pow]
 exact mul_dvd_mul ((pow_dvd_pow_of_dvd gs 3).trans (pow_dvd_pow _ (by decide:3≤4))) du
private theorem norm_pole49 {P t R V:K[X]} (square: ∃s:K[X],P=s^2)
  (cut:t^4∣P) (cop:IsCoprime R f.H) (hit:f.H^3∣P^3*V) (paid:R*t^2∣V):
  f.H^3*R*t^6∣P^2*V:=by
 obtain ⟨s,e⟩:=square
 obtain ⟨m,hm⟩:t^2∣s:=by
  apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
  rw[←pow_mul,←e];exact cut
 obtain ⟨Q,hQ⟩:=paid
 rw[hm] at e
 have h:f.H^3∣(t*m)^14*Q:=by
  apply (show IsCoprime (f.H^3) (R) from cop.symm.pow_left).dvd_of_dvd_mul_left
  rw[e,hQ] at hit
  convert dvd_mul_of_dvd_left hit (m^8) using 1
  ring
 obtain ⟨u,hu⟩:=norm_charge49 h
 refine ⟨u,?_⟩
 rw[e,hQ]
 calc
  _=R*t^6*((t*m)^4*Q):=by ring
  _=_:=by rw[hu];ring
private theorem pole_d49:v.t^2∣a.d:=by
 apply (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide:2≠0)).mp
 rw[←pow_mul,←a.d2,nD]
 exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
private theorem pole_norm54 (reg:p.regular z):p.r z*v.t^2∣a.norm:=by
 have cd:p.r z*v.t^2∣a.c*a.d:=
  (mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2≤3))).trans (a.share49 a reg)
 have dd:p.r z*v.t^4∣a.d^2:=by
  rw[←a.d2,nD,mul_comm (v.t^4*p.r y^4)]
  exact mul_dvd_mul (v.e_div w reg y a.s) (dvd_mul_right _ _)
 unfold norm
 exact dvd_add (dvd_add (dvd_mul_of_dvd_right (cA49 a reg) _) (dvd_mul_of_dvd_right cd _))
  (dvd_mul_of_dvd_right ((mul_dvd_mul dvd_rfl (pow_dvd_pow _ (by decide:2≤4))).trans dd) _)
include a in
theorem not_two {x:K} (b:v.Ratio w z x) (wide:f.Wider) (reg:p.regular z)
  (cop:IsCoprime (p.r y) b.d) (en:v.cE w z y≠0):False:=by
 have cut:v.t^4∣pi (f:=f) z:=by
  have d:v.t^4∣f.a z:=by rw[j.ea _ a.hz.mem];exact dvd_mul_of_dvd_right v.at4 _
  apply core_factor d
  obtain ⟨q0,eq⟩:=d
  rw[eq,derivative_mul,derivative_fourth,zero_mul,zero_add]
  exact dvd_mul_right _ _
 have ct:IsCoprime (p.r y) (v.t^2):=cop.of_isCoprime_of_dvd_right b.pole_d49
 have rz:p.r z∣b.d^2:=by
  rw[←b.d2,nD]
  exact dvd_mul_of_dvd_right (v.e_div w reg x b.s) _
 have cz:IsCoprime (p.r y) (p.r z):=
  (show IsCoprime (p.r y) (b.d^2) from cop.pow_right).of_isCoprime_of_dvd_right rz
 have div:f.H^3*((p.r y)^4*p.r z)*v.t^6∣pi (f:=f) z^2*a.norm:=by
  apply norm_pole49 ((derivative_eq_zero_iff_sq _).mp (core47_flat (f.a z))) cut
   (a.hy.cop.pow_left.mul_left a.hz.cop) a.norm_h
  rw[mul_assoc]
  exact (cz.mul_right ct).pow_left.mul_dvd (a.norm_s (a.c_dvd b wide reg cop)) (a.pole_norm54 reg)
 have n:=mul_ne_zero (pow_ne_zero 2 (core47_nonzero (f.an z a.hz.mem)))
  (a.norm_ne wide (a.dn en))
 have k:=natDegree_le_of_dvd div n
 have pn:=mul_ne_zero (pow_ne_zero 4 a.hy.rn) a.hz.rn
 rw[natDegree_mul (mul_ne_zero (pow_ne_zero _ f.hn) pn) (pow_ne_zero _ v.tn),
  natDegree_pow (p:=v.t),natDegree_mul (pow_ne_zero _ f.hn) pn,
  natDegree_mul (pow_ne_zero _ a.hy.rn) a.hz.rn,natDegree_pow,natDegree_pow,←a.same] at k
 have m:=k.trans natDegree_mul_le
 have:=v.td4 a.hz
 have:=a.norm_degree wide
 rw[natDegree_pow] at m
 have:=low_sum51 (f:=f)
 have:=a.hz.rg
 have:=p.pi_short wide a.hz
 have:=v.td wide a.hz
 have:=p.cap2 a.hz
 have:=f.hd
 omega
end
end Ratio
section
theorem azero (w:f.Rich) (wide:f.Wider) {z y:K} (hz:p.Good z) (hy:p.Good y)
  (same:(p.r z).natDegree=(p.r y).natDegree) (flat:p.d z y=0)
  (ord:(j.h z).natDegree≤(j.h y).natDegree) (s:p.Strip z y) (e:v.cE w z y=0):v.cA w z y=0:=by
 have div:=v.pull_hit w z y s hz hy same flat
 rw[v.scaleE w _ _ s] at e
 have ne:=(mul_eq_zero.mp e).resolve_left (pow_ne_zero _ s.bn)
 rw[v.scaleA w _ _ s]
 apply mul_eq_zero_of_right
 rw[nD,ne,mul_zero,zero_mul,add_zero] at div
 by_contra n
 have nn:=mul_ne_zero (pow_ne_zero 4 (core47_nonzero (f.an z hz.mem))) n
 have d:=(natDegree_le_of_dvd div nn).trans natDegree_mul_le
 have:=v.degC w wide hz hy same ord s
 have:=p.cap s hz
 rw[natDegree_pow,natDegree_pow] at d
 have:=p.cap1 z
 have:=hz.hw
 have:=hz.rg
 have:=v.td wide hz
 have:=p.pi_short wide hz
 have:=low_sum51 (f:=f)
 have:=f.hd
 omega
structure Equiv (w:f.Rich) where
 z:K
 V:Finset K
 size:48000000≤ V.card
 loss:S.card≤ V.card+510000000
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
end Family47
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Fourth47
end
end UnitGroupOfFourthLinearEquiv47
