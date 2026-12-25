import ProximityPrize.SubmissionBinaryLower.Project67
set_option linter.all false

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
open Polynomial B6444Field J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem gap67 {h x y:F[X]} (dh:h.natDegree=32768) (dy:y.natDegree≤19000)
 (eq:h*x+y=0):x=0∧y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩

private theorem pair67 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:1345<u.natDegree) (db:b.natDegree≤1345) (e:a*u+b*v=0):a=0∧b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private theorem translate67 {A B C₀ D E G p e u:F[X]} [PerfectRing F 2] (η:BF64 →+* F)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (top:3200<max (p^64).natDegree (e^64).natDegree)
 (eu:u=linear η lowIndex4*e^64+p^64)
 (dA:A.natDegree≤1345) (dB:B.natDegree≤1345) (dC:C₀.natDegree≤1345)
 (dD:D.natDegree≤1345) (dE:E.natDegree≤1345) (dG:G.natDegree≤1345)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤21)) (dp:p.natDegree≤269) (de67:e.natDegree≤269) (large:246≤max p.natDegree e.natDegree) (cn:C₀≠0)
 (eq:linear η highIndex4*form65 A B C₀ u (e^64)+form65 D E G u (e^64)=0)
 (mix:p*C₀=e*G):False:=by
 let y:=linear η rowY
 let h:=linear η rowH
 let l:=linear η lowIndex4
 have dy:y.natDegree≤32:=linear_degree_le η rowY 5 (by decide)
 have dl:l.natDegree≤32:=linear_degree_le η lowIndex4 5 (by decide)
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree≤1345) (db:b.natDegree≤1345) (dc:c.natDegree≤1345):
    (a*l^2+b*l+c).natDegree≤1409:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have dv:V.natDegree≤1409:=bound A B C₀ dA dB dC
 have dw:W.natDegree≤1409:=bound D E G dD dE dG
 have dd:(D+A*y).natDegree≤1409:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree≤1409:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree≤1441:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply minor67 η (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
  dv dd de dg (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at nz ⊢ <;> tauto) dp de67 large en cp top
 ·exact ident.symm ▸ cn
 ·rw[high67 η] at eq
  change (y+h^64)*form65 A B C₀ u (e^64)+form65 D E G u (e^64)=0 at eq
  change u=l*e^64+p^64 at eu
  rw[eu] at eq
  change form65 A B V (p^64) (e^64)*h^64+form65 (D+A*y) (E+B*y) (W+V*y) (p^64) (e^64)=0
  unfold form65 at *
  rw[CharTwo.add_sq] at eq
  unfold W V
  linear_combination eq
 ·change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[ident]
  unfold form65 V W
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) mix

theorem conic67 [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {p A B C₀ D E G:F[X]}
 (f:Frame S 64 32768 (linear η highIndex4) (linear η lowIndex4) p)
 (lo:15776≤S.U.natDegree) (hi:S.U.natDegree≤17216)
 (dA:A.natDegree≤1345) (dB:B.natDegree≤1345) (dC:C₀.natDegree≤1345)
 (dD:D.natDegree≤1345) (dE:E.natDegree≤1345) (dG:G.natDegree≤1345)
 (eq:linear η highIndex4*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)
 (mix:p*C₀=S.e*G):
 A=0∧B=0∧C₀=0∧D=0∧E=0∧G=0:=by
 let h:=linear η highIndex4
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=64*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have dh:h.natDegree=32768:=linear_degree η highIndex4 15 (by decide) (by decide +kernel)
 change h*form65 A B C₀ u v+form65 D E G u v=0 at eq
 by_cases z:C₀=0
 ·have zg:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold form65 at eq
   rw[z,zg] at eq
   linear_combination eq
  have cap:(D*u+E*v).natDegree≤19000:=by
   apply (natDegree_add_le _ _).trans
   apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap67 dh cap rel
  obtain ⟨za,zb⟩:=pair67 f.un f.redU (by omega) dB wa
  obtain ⟨zd,ze⟩:=pair67 f.un f.redU (by omega) dE wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have nz:A≠0∨B≠0∨(C₀≠0∧S.e.natDegree≤21):=by
  by_cases sm:S.e.natDegree≤21
  ·exact .inr (.inr ⟨z,sm⟩)
  suffices A≠0∨B≠0 from by tauto
  by_contra! nz
  unfold form65 at eq
  rw[nz.1,nz.2] at eq
  have rel:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination eq
  have cut:1345<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair67 vn f.redU.symm.pow_right cut dD
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact rel)
  obtain ⟨r,_⟩:=pair67 vn f.redU.symm cut dE w
  exact z (gap67 dh (dG.trans (by decide)) r).1
 exfalso
 have cp:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:3200<max (p^64).natDegree (S.e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply translate67 (u:=S.U) η f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) (by omega) (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet.A67
