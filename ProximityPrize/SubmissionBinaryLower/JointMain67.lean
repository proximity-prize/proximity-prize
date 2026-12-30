import ProximityPrize.SubmissionBinaryLower.Squeeze67
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option Elab.async false
set_option linter.all false
section UnitMap67
section EarlierProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem unU {m:ℕ} {a:F[X]} {x:F} (u:a.eval x=0) (d:a.natDegree≤m):
 ∃r:F[X],a=(Polynomial.X-C x)*r ∧ r.natDegree≤m-1 ∧ (a≠0→0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine ⟨r,e,?_⟩
 by_cases zr:r=0
 ·simp [zr] at e
  simp [zr,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) zr,natDegree_X_sub_C] at d
 exact ⟨by omega,fun _=>by omega⟩

private lemma jm_cancel_low {R:Type*} [CommRing R] (x p e H A B C₀ D V G:R)
  (h:((x*A)*p^2+(x*B)*p*e+(x*C₀)*e^2)*H+((x*D)*p^2+(x*V)*p*e+(x*G)*e^2)=0):
  x*((A*p^2+B*p*e+C₀*e^2)*H+(D*p^2+V*p*e+G*e^2))=x*0:=by
 rw[mul_zero]
 calc x*((A*p^2+B*p*e+C₀*e^2)*H+(D*p^2+V*p*e+G*e^2))
   = ((x*A)*p^2+(x*B)*p*e+(x*C₀)*e^2)*H+((x*D)*p^2+(x*V)*p*e+(x*G)*e^2):=by ring
  _ = 0:=h

private lemma jm_cancel_high {R:Type*} [CommRing R] (x p e U Y0 A B C₀ D V G:R)
  (h:p*((x*A)^64*U^2+(x*B)^64*U+(x*C₀)^64)=
   e*(Y0*((x*A)^64*U^2+(x*B)^64*U+(x*C₀)^64)+((x*D)^64*U^2+(x*V)^64*U+(x*G)^64))):
  x^64*(p*(A^64*U^2+B^64*U+C₀^64))=
  x^64*(e*(Y0*(A^64*U^2+B^64*U+C₀^64)+(D^64*U^2+V^64*U+G^64))):=by
 simp only[mul_pow] at h
 have hfac:∀ u v w:R,x^64*u*U^2+x^64*v*U+x^64*w=x^64*(u*U^2+v*U+w):=fun u v w=>by ring
 rw[hfac,hfac] at h
 calc x^64*(p*(A^64*U^2+B^64*U+C₀^64))
   = p*(x^64*(A^64*U^2+B^64*U+C₀^64)):=by ring
  _ = e*(Y0*(x^64*(A^64*U^2+B^64*U+C₀^64))+x^64*(D^64*U^2+V^64*U+G^64)):=h
  _ = x^64*(e*(Y0*(A^64*U^2+B^64*U+C₀^64)+(D^64*U^2+V^64*U+G^64))):=by ring

private lemma jm_prim_step [IsAlgClosed F] [PerfectRing F 2] (η:BF64 →+* F)
 {e p a b c d f g:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269) (dm:m≤22)
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤21)) (prim:Prim67 a b c d f g)
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η rowY*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 have dl:∀x:F,(derivative (linear η ueg)).eval x≠0:=by
  obtain ⟨r,nr,eq⟩:=u1v η
  intro x;rw[eq,eval_C];exact nr
 obtain ⟨za,zb,hp,dd',df',dg',M,mn,eq,cap⟩:=uDdp (unt η) (degH67 η) dl
   cp en top dp de (da.trans dm) (db.trans dm) (dc.trans dm) (dd.trans dm) (df.trans dm)
   (dg.trans dm) (nz.imp_right (fun h=> h.imp_right And.left)) prim low high
 obtain ⟨cn,es⟩:c≠0∧e.natDegree≤21:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using nz
 apply unit67 η mn cn en es hp dp dd' df' dg' eq cap
 ·simpa only[za,zb,zero_mul,zero_add] using low
 simpa only[za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using high

theorem uAkh [IsAlgClosed F] [PerfectRing F 2] (η:BF64 →+* F)
 {e p a b c d f g:F[X]} {m:ℕ}
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269) (dm:m≤22)
 (da:a.natDegree≤m) (db:b.natDegree≤m) (dc:c.natDegree≤m)
 (dd:d.natDegree≤m) (df:f.natDegree≤m) (dg:g.natDegree≤m)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤21))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η rowY*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 induction m generalizing a b c d f g with
 | zero=>
  by_cases prim:Prim67 a b c d f g
  ·exact jm_prim_step η cp en top dp de dm da db dc dd df dg nz prim low high
  unfold Prim67 at prim;push Not at prim
  obtain ⟨x,za,zb,zc,_,_,_,_⟩:=prim
  obtain ⟨_,_,_,ha⟩:=unU za da;obtain ⟨_,_,_,hb⟩:=unU zb db;obtain ⟨_,_,_,hc⟩:=unU zc dc
  have pos:0<0:=nz.elim ha (fun h=>h.elim hb (fun t=>hc t.1));exact Nat.lt_irrefl 0 pos
 | succ m ih=>
  by_cases prim:Prim67 a b c d f g
  ·exact jm_prim_step η cp en top dp de dm da db dc dd df dg nz prim low high
  unfold Prim67 at prim;push Not at prim
  obtain ⟨x,za,zb,zc,zd,zf,zg,_⟩:=prim
  obtain ⟨A,ea,ua,_⟩:=unU za da
  obtain ⟨B,eb,ub,_⟩:=unU zb db
  obtain ⟨C₀,ec,uc,_⟩:=unU zc dc
  obtain ⟨D,ed,ud,_⟩:=unU zd dd
  obtain ⟨V,ef,uf,_⟩:=unU zf df
  obtain ⟨G,eg,ug,_⟩:=unU zg dg
  apply ih (Nat.le_of_succ_le dm) ua ub uc ud uf ug
  ·rw[ea,eb,ec] at nz
   exact nz.imp right_ne_zero_of_mul (fun h=>h.imp right_ne_zero_of_mul (fun t=>⟨right_ne_zero_of_mul t.1,t.2⟩))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,ef,eg] at low
   exact jm_cancel_low _ _ _ _ _ _ _ _ _ _ low
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  rw[ea,eb,ec,ed,ef,eg] at high
  exact jm_cancel_high _ _ _ _ _ _ _ _ _ _ _ high
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof

set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

theorem uAlB (η:BF64 →+* F)
 {e p a b c d f g:F[X]}
 (cp:IsCoprime e p) (en:e≠0) (top:246≤max p.natDegree e.natDegree)
 (dp:p.natDegree≤269) (de:e.natDegree≤269)
 (da:a.natDegree≤22) (db:b.natDegree≤22) (dc:c.natDegree≤22)
 (dd:d.natDegree≤22) (df:f.natDegree≤22) (dg:g.natDegree≤22)
 (nz:a≠0∨b≠0∨(c≠0∧e.natDegree≤21))
 (low:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)
 (high:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η rowY*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have nn {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have hd (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have hl (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[leval_map]
  have cm:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[cm];simp[φ]
 apply uAkh (m:=22) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) (cp.map φ) (nn en) (by rwa[hd,hd]) (by rwa[hd]) (by rwa[hd])
   le_rfl (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd]) (by rwa[hd])
 ·rw[hd]
  exact nz.imp nn (fun h=>h.imp nn (fun t=>⟨nn t.1,t.2⟩))
 ·simpa only[map_add,map_mul,map_pow,map_zero,hl] using congrArg φ low
 simpa only[map_add,map_mul,map_pow,hl] using congrArg φ high
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitMap67

section UnitProject67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem lift67 {x y a r:F[X]} (cp:IsCoprime y x)
 (dy:3272<y.natDegree) (da:a.natDegree≤3272) (k:ℕ) (e:a*x^k+r*y=0):
 a=0∧r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(cp.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans da)
 have ny:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact ⟨z,(mul_eq_zero.mp e).resolve_right ny⟩

private theorem uAD8 {a b c d f x y:F[X]} (cp:IsCoprime y x)
 (dy:3272<y.natDegree)
 (da:a.natDegree≤3272) (db:b.natDegree≤3272) (dc:c.natDegree≤3272)
 (dd:d.natDegree≤3272) (df:f.natDegree≤3272)
 (eq:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0∧b=0∧c=0∧d=0∧f=0:=by
 obtain ⟨za,z⟩:=lift67 (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) cp dy da 4 (by linear_combination eq)
 obtain ⟨zb,z⟩:=lift67 (r:=c*x^2+d*x*y+f*y^2) cp dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=lift67 (r:=d*x+f*y) cp dy dc 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=lift67 (r:=f) cp dy dd 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩

theorem uAXP {A B C₀ D E G a b c d f g x y:F[X]} (cp:IsCoprime y x)
 (top:3272<max x.natDegree y.natDegree)
 (dA:A.natDegree≤1636)
 (dB:B.natDegree≤1636)
 (dC₀:C₀.natDegree≤1636)
 (dD:D.natDegree≤1636)
 (dE:E.natDegree≤1636)
 (dG:G.natDegree≤1636)
 (da:a.natDegree≤1636)
 (db:b.natDegree≤1636)
 (dc:c.natDegree≤1636)
 (dd:d.natDegree≤1636)
 (df:f.natDegree≤1636)
 (dg:g.natDegree≤1636)
 (eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y) (l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *
 let q0:=(A*d)-(D*a)
 have h0:q0.natDegree≤3272:=by
  unfold q0
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dA dd))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dD da))
 let q1:=(A*f+B*d)-(D*b+E*a)
 have h1:q1.natDegree≤3272:=by
  unfold q1
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA df)) (natDegree_mul_le.trans (Nat.add_le_add dB dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD db)) (natDegree_mul_le.trans (Nat.add_le_add dE da))))
 let q2:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:q2.natDegree≤3272:=by
  unfold q2
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dA dg)) (natDegree_mul_le.trans (Nat.add_le_add dB df)))) (natDegree_mul_le.trans (Nat.add_le_add dC₀ dd))))
  ·exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dD dc)) (natDegree_mul_le.trans (Nat.add_le_add dE db)))) (natDegree_mul_le.trans (Nat.add_le_add dG da))))
 let q3:=(B*g+C₀*f)-(E*c+G*b)
 have h3:q3.natDegree≤3272:=by
  unfold q3
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dB dg)) (natDegree_mul_le.trans (Nat.add_le_add dC₀ df))))
  ·exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add dE dc)) (natDegree_mul_le.trans (Nat.add_le_add dG db))))
 let q4:=(C₀*g)-(G*c)
 have h4:q4.natDegree≤3272:=by
  unfold q4
  apply (natDegree_sub_le _ _).trans
  apply max_le
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dC₀ dg))
  ·exact (natDegree_mul_le.trans (Nat.add_le_add dG dc))
 have z:q0=0∧q1=0∧q2=0∧q3=0∧q4=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain ⟨z4,z3,z2,z1,z0⟩:=uAD8 cp.symm u h4 h3 h2 h1 h0 (by
    unfold q0 q1 q2 q3 q4
    linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply uAD8 cp u h0 h1 h2 h3 h4
  unfold q0 q1 q2 q3 q4
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z
 unfold q0 at z0
 unfold q1 at z1
 unfold q2 at z2
 unfold q3 at z3
 unfold q4 at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof

set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private theorem filterMul (i:ℕ) (p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private theorem rootAux [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases eq:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,eq]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,←C_mul_X_pow_eq_monomial,mul_pow,←map_pow,d,←pow_mul,mul_left_comm,←pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,eq]
  simp[coeff_residue,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64∧64*q.natDegree≤p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have bound:(residue 64 i p).natDegree≤p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega

private theorem project {A B C₀ a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 64 i A=Polynomial.X^i*a^64)
 (eb:residue 64 i B=Polynomial.X^i*b^64)
 (ec:residue 64 i C₀=Polynomial.X^i*c^64):
 residue 64 i (form65 A B C₀ (p^64) (e^64))=Polynomial.X^i*(form65 a b c p e)^64:=by
 unfold form65
 rw[residue_add,residue_add,←pow_mul,←pow_mul, show (64*2:ℕ)=2*64 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,ea,eb,ec]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem uAHX (a b c p e:F[X]):
 (form65 a b c p e)^64=form65 (a^64) (b^64) (c^64) (p^64) (e^64):=by
 unfold form65
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring

private theorem uvW {A B:F[X]} (nz:A≠0∨B≠0):
 ∃ i:ℕ,residue 64 i A≠0∨residue 64 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 ·exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩

theorem uAiS [PerfectRing F 2] (η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}
 (dA:A.natDegree≤1409) (dB:B.natDegree≤1409) (dC:C₀.natDegree≤1409)
 (dD:D.natDegree≤1409) (dE:E.natDegree≤1409) (dG:G.natDegree≤1441)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤21)) (dp:p.natDegree≤269) (de67:e.natDegree≤269) (large:246≤max p.natDegree e.natDegree)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (top:3272<max (p^64).natDegree (e^64).natDegree)
 (live:form65 A B C₀ (linear η ueg) 1≠0)
 (eq:form65 A B C₀ (p^64) (e^64)*(linear η rowH)^64+form65 D E G (p^64) (e^64)=0)
 (mix:p*form65 A B C₀ (linear η ueg) 1=
  e*((linear η rowY)*form65 A B C₀ (linear η ueg) 1+form65 D E G (linear η ueg) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 64 i A≠0 ∨ residue 64 i B≠0 ∨ (residue 64 i C₀≠0∧e.natDegree≤21):=by
  rcases nz with a|b|⟨c,de⟩
  ·obtain ⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact ⟨i,h.imp_right Or.inl⟩
  ·obtain ⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact ⟨i,h.imp_right Or.inl⟩
  obtain ⟨i,h⟩:=uvW (A:=C₀) (B:=C₀) (.inl c)
  exact ⟨i,h.elim (fun t=>.inr (.inr ⟨t,de⟩)) (fun t=>.inr (.inr ⟨t,de⟩))⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i C₀
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η rowH
 let y:=linear η rowY
 let l:=linear η ueg
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 64 i) eq
  have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,←mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^6)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide,
     uAHX,uAHX] at up
 let N:=form65 (a^64) (b^64) (c^64) l 1
 let T:=form65 (d^64) (f^64) (g^64) l 1
 have rel:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply uAXP cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^64) (e^64)*h^64+form65 D E G (p^64) (e^64)=0 at eq
  linear_combination form65 A B C₀ (p^64) (e^64)*up-form65 (a^64) (b^64) (c^64) (p^64) (e^64)*eq
 have link:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at mix
  apply mul_left_cancel₀ live
  change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0∨b≠0∨(c≠0∧e.natDegree≤21):=by
  rcases hi with u|v|⟨w,sm⟩
  ·exact .inl (by intro zz;apply u;simp [ea,zz])
  ·exact .inr (.inl (by intro zz;apply v;simp [eb,zz]))
  exact .inr (.inr ⟨by intro zz;apply w;simp[ec,zz],sm⟩)
 have small:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp cp
 apply uAlB (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η small en large dp de67
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn low
 simpa only[N,T,form65,mul_one,one_pow] using link
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end UnitProject67

section UnitLayer67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw J65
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

private theorem uAm1 {A B C₀ D E G p e u:F[X]} [PerfectRing F 2] (η:BF64 →+* F)
 (en:e≠0) (cp:IsCoprime (e^64) (p^64))
 (top:3272<max (p^64).natDegree (e^64).natDegree)
 (eu:u=linear η ueg*e^64+p^64)
 (dA:A.natDegree≤1345) (dB:B.natDegree≤1345) (dC:C₀.natDegree≤1345)
 (dD:D.natDegree≤1345) (dE:E.natDegree≤1345) (dG:G.natDegree≤1345)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤21)) (dp:p.natDegree≤269) (de67:e.natDegree≤269) (large:246≤max p.natDegree e.natDegree) (cn:C₀≠0)
 (eq:linear η ujv*form65 A B C₀ u (e^64)+form65 D E G u (e^64)=0)
 (mix:p*C₀=e*G):False:=by
 let y:=linear η rowY
 let h:=linear η rowH
 let l:=linear η ueg
 have dy:y.natDegree≤32:=ujC η rowY 5 (by decide)
 have dl:l.natDegree≤32:=ujC η ueg 5 (by decide)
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
 apply uAiS η (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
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

theorem uAbE [PerfectRing F 2] (η:BF64 →+* F) {S:Source F} {p A B C₀ D E G:F[X]}
 (f:Frame S 64 32768 (linear η ujv) (linear η ueg) p)
 (lo:15776≤S.U.natDegree) (hi:S.U.natDegree≤17216)
 (dA:A.natDegree≤1345) (dB:B.natDegree≤1345) (dC:C₀.natDegree≤1345)
 (dD:D.natDegree≤1345) (dE:E.natDegree≤1345) (dG:G.natDegree≤1345)
 (eq:linear η ujv*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)
 (mix:p*C₀=S.e*G):
 A=0∧B=0∧C₀=0∧D=0∧E=0∧G=0:=by
 let h:=linear η ujv
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=64*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have dh:h.natDegree=32768:=udv η ujv 15 (by decide) (by decide +kernel)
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
 have top:3272<max (p^64).natDegree (S.e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply uAm1 (u:=S.U) η f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) (by omega) (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof

set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


open ucw J65 A67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
private theorem uAnM (f:Frame S 64 32768 hiK loK p)
 (lo:15776≤S.U.natDegree) (hi:S.U.natDegree≤17216)
 (cc:max S.e.natDegree p.natDegree≤269)
 {B:ℕ} (cheap:269+1345≤B) (no:¬Witness S B)
 (w:Fin 3→Bool→K[X]) (dw:∀j i,(w j i).natDegree≤1345)
 (eq:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at eq
 rw[Fin.sum_univ_three] at eq
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at eq
 have div:S.U∣w 2 true+hiK*w 2 false:=by
  apply (f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine ⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩
  change _*v^2=_
  linear_combination eq
 have mix:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true
  let b:=w 2 false
  have da:=dw 2 true
  have db:=dw 2 false
  change a.natDegree≤1345 at da
  change b.natDegree≤1345 at db
  change S.U∣a+hiK*b at div
  have eq:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have short:S.e*a-p*b=0:=by
   by_contra ne
   apply no
   apply f.witness
   refine ⟨1,by decide,_,ne,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans cc) da).trans cheap))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans cc) db).trans cheap))))
   intro R _ _ σ x y nil hJ hU _
   rw[pow_one] at nil
   rw[nil,add_zero,eq]
   obtain ⟨z,hz⟩:=div
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp short).symm
 have rel:hiK*form65 (w 0 false) (w 1 false) (w 2 false) S.U v+
   form65 (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold form65
  linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4,z5⟩:=uAbE ηK f lo hi (dw 0 false) (dw 1 false) (dw 2 false)
   (dw 0 true) (dw 1 true) (dw 2 true) rel mix
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5

theorem Frame.uATS (f:Frame S 64 32768 hiK loK p)
 (lo:15776≤S.U.natDegree) (hi:S.U.natDegree≤17216)
 (k n c r B:ℕ) (ek:k≤1345) (ene:n=2) (ec:c≤269)
 (cc:max S.e.natDegree p.natDegree≤c)
 (cheap:269+1345≤B) (pos:0<r) (low:r≤64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 by_contra no
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤32768+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree≤32768:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1)) (i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have eq (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have u0:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[←zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uAnM f lo hi (cc.trans ec) cheap no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact no (f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.ucG
end UnitLayer67

section UnitJointMain67
set_option maxHeartbeats 580000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K} {P D:ℕ} {h l p:K[X]}


/-- A rectangular interpolation with two high columns and arbitrarily many
source layers.  Their two degree ranges are disjoint. -/
theorem Frame.u0e (f:Frame S P D h l p)
    (hd:h.natDegree=D) (c k n r B:ℕ)
    (cc:max S.e.natDegree p.natDegree≤c)
    (small:k<S.U.natDegree) (gap:k+n*S.U.natDegree<D)
    (pos:0<r) (low:r≤P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans cc),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  ·apply (natDegree_sub_le _ _).trans
   apply le_trans _ cc
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree≤S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:= (p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree≤D+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) h z.2.1).natDegree≤D:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤D+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[←add_mul,Nat.add_sub_of_le (show z.1.val≤n by omega)]
 have inj (u:Fin (n+1) × I→K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by

  let b (i:Bool) (j:Fin (n+1)):=row (fun z:Fin (k+1)=>u (j,i,z))
  let block (i:Bool):=∑j:Fin (n+1),b i j*v^j.val*S.U^(n-j.val)
  have db (i:Bool):(block i).natDegree<D:=by
   apply lt_of_le_of_lt _ gap
   apply natDegree_sum_le_of_forall_le
   intro j _
   apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[add_assoc,natDegree_pow,show (S.U^(n-j.val)).natDegree=(n-j.val)*S.U.natDegree by rw[natDegree_pow]]
   refine Nat.add_le_add (row_deg _) ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
   rw[←add_mul,Nat.add_sub_of_le (show j.val≤n by omega)]
  have kill (i:Bool) (zero:block i=0):∀j,b i j=0:=by
   refine uk4.layers f.un f.redU n (b i) ?_ zero
   intro j div
   by_contra nz
   exact (not_le.mpr small) ((natDegree_le_of_dvd div nz).trans (row_deg _))
  intro zero
  have eq:block true+h*block false=0:=by
   rw[←zero,Fintype.sum_prod_type]
   unfold block
   rw[Finset.mul_sum,←Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro j _
   have pair:(∑i:I,C (u (j,i))*H i)=b true j+h*b false j:=by
    change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,b,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[←mul_assoc h (b false j*v^j.val),←mul_assoc h (b false j),
    ←add_mul,←add_mul,←pair,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:block false=0:=by
   by_contra nz
   have hn:h≠0:=by intro zero;rw[zero,natDegree_zero] at hd;omega
   have deg:=natDegree_mul hn nz
   rw[eq_neg_of_add_eq_zero_right eq,natDegree_neg] at deg
   have:=db true
   omega
  rw[z,mul_zero,add_zero] at eq
  apply ne
  funext ⟨j,i,t⟩
  cases i
  ·exact row_zero _ (kill false z j) t
  exact row_zero _ (kill true eq j) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using count
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top inj (by rwa[f.len]) nc
 exact f.witness ⟨r,pos,g,gn,dg.trans_lt high,hg⟩


/-- The first rectangle leaves enough unused roots for a tall stack.
A second stack buys room for the final low order interpolation. -/
theorem Frame.uD0H (f:Frame S 64 32768 h l p) (hd:h.natDegree=32768)
  (sep:S.U.Separable) (lo:17248≤S.U.natDegree) (hi:S.U.natDegree≤31000):
  ∃ M:ℕ, Witness S M ∧ 576*M≤2097152+265*S.U.natDegree:=by
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 let c:=S.U.natDegree/64
 have cc:max S.e.natDegree p.natDegree≤c:=by unfold c;omega
 have cl:269≤c ∧ 64*c≤S.U.natDegree ∧ S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=(32768+S.U.natDegree+3*c)/3
 have ini:=f.witness (f.u8T hd 1 c (3*c) 3 M cc (by omega) (by omega)
    (by decide) (by decide) (by unfold M;omega) (by omega))
 let k:=49*c/43
 let N:=(32768+k+45*S.U.natDegree)/49
 have step1:=f.ujm sep hd ini c k 45 49 N cc
   (by unfold M k;omega) (by unfold N k;omega) (by decide) (by decide)
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have step2:=f.ujm sep hd step1 c (2*c) 30 40 R cc
   (by unfold N k;omega) (by unfold R;omega) (by decide) (by decide)
   (by unfold R;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have last:=f.ujm sep hd step2 c (9*c) 4 9 T cc
   (by unfold R;omega) (by unfold T;omega) (by decide) (by decide)
   (by unfold T;omega) (by omega)
 exact ⟨T,last,by unfold T;omega⟩

end
end ProximityPrize.SubmissionBinaryLower.ucG

section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG
open ucw Polynomial ubl ubY ucB ubQ ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E}
theorem uCRL (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^4)) (ed:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  31000≤(U.natDegree:ℤ) ∨
    320*Mass (A.secondG B) U sites≤2097152+133*(U.natDegree:ℤ) ∧
     ((U.natDegree:ℤ)≤12032 ∨
       576*Mass (A.secondG B) U sites≤2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e jn en gd ed num sites ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top

 by_cases hi:31000≤S.U.natDegree
 ·left;omega
 right
 have hd:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 by_cases wide:17248≤S.U.natDegree
 ·obtain ⟨M,hM,price⟩:=f.uD0H hd sep wide (by omega)
  have:=bound M hM
  omega
 let c:=S.U.natDegree/64
 let M:=(32768+5*c+2*S.U.natDegree)/5
 have initial : Witness S M:=by
  by_cases mid:15776≤S.U.natDegree
  ·exact f.uATS mid (by omega) (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  exact f.u0e hd c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
 have pay:=bound _ initial
 by_cases done:S.U.natDegree≤12032
 ·unfold M c at pay;omega
 let B:=(32768+2*c+30*S.U.natDegree)/40
 have intermediate:=f.ujm sep hd initial c (2*c) 30 40 B
   (by unfold c;omega) (by unfold M c;omega) (by unfold B c;omega)
   (by decide) (by decide) (by unfold B;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have next:=f.ujm sep hd intermediate c (9*c) 4 9 T
   (by unfold c;omega) (by unfold B c;omega) (by unfold T c;omega)
   (by decide) (by decide) (by unfold T;omega) (by omega)
 have estimate:=bound T next
 unfold T c at estimate
 unfold M c at pay
 omega

end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitJointMain67
