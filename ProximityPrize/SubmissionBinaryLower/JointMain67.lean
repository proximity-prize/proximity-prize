import ProximityPrize.SubmissionBinaryLower.Squeeze67
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
local notation "oT" => (by omega)
set_option Elab.async false
set_option linter.all false
section UnitMap67
section EarlierProof
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wb{m:ℕ}{a:F[X]}{x:F}(u:a.eval x=0)(d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r/\r.natDegree<=m-1/\(a≠0->0<m):=by
 obtain⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u)
 refine⟨r,e,?_⟩
 by_cases b:r=0
 ·simp[b] at e
  simp[b,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) b,natDegree_X_sub_C] at d
 exact⟨by omega,fun _=>by omega⟩
private lemma wo{R:Type*} [CommRing R](x p e H A B C₀ D V G:R)
  (h:((x*A)*p^2+(x*B)*p*e+(x*C₀)*e^2)*H+((x*D)*p^2+(x*V)*p*e+(x*G)*e^2)=0):
  x*((A*p^2+B*p*e+C₀*e^2)*H+(D*p^2+V*p*e+G*e^2))=x*0:=by
 rw[mul_zero]
 calc x*((A*p^2+B*p*e+C₀*e^2)*H+(D*p^2+V*p*e+G*e^2))
   = ((x*A)*p^2+(x*B)*p*e+(x*C₀)*e^2)*H+((x*D)*p^2+(x*V)*p*e+(x*G)*e^2):=by ring
  _=0:=h
private lemma wn{R:Type*} [CommRing R](x p e U b A B C₀ D V G:R)
  (h:p*((x*A)^64*U^2+(x*B)^64*U+(x*C₀)^64)=
   e*(b*((x*A)^64*U^2+(x*B)^64*U+(x*C₀)^64)+((x*D)^64*U^2+(x*V)^64*U+(x*G)^64))):
  x^64*(p*(A^64*U^2+B^64*U+C₀^64))=
  x^64*(e*(b*(A^64*U^2+B^64*U+C₀^64)+(D^64*U^2+V^64*U+G^64))):=by
 simp only[mul_pow] at h
 have a:∀ u v w:R,x^64*u*U^2+x^64*v*U+x^64*w=x^64*(u*U^2+v*U+w):=fun u v w=>by ring
 rw[a,a] at h
 calc x^64*(p*(A^64*U^2+B^64*U+C₀^64))
   = p*(x^64*(A^64*U^2+B^64*U+C₀^64)):=by ring
  _=e*(b*(x^64*(A^64*U^2+B^64*U+C₀^64))+x^64*(D^64*U^2+V^64*U+G^64)):=h
  _=x^64*(e*(b*(A^64*U^2+B^64*U+C₀^64)+(D^64*U^2+V^64*U+G^64))):=by ring
private lemma wi[IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)
 {e p a b c d f g:F[X]}{m:ℕ}
 (t:IsCoprime e p)(q:e≠0)(top:246<=max p.natDegree e.natDegree)
 (o:p.natDegree<=269)(y:e.natDegree<=269)(k:m<=22)
 (u:a.natDegree<=m)(db:b.natDegree<=m)(v:c.natDegree<=m)
 (w:d.natDegree<=m)(z:f.natDegree<=m)(dg:g.natDegree<=m)
 (s:a≠0\/b≠0\/(c≠0/\e.natDegree<=21))(n:bil a b c d f g)
 (l:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (j:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η akR*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 have A:∀x:F,(derivative (linear η ueg)).eval x≠0:=by
  obtain⟨r,nr,eq⟩:=u1v η
  intro x;rw[eq,eval_C];exact nr
 obtain⟨za,zb,hp,dd',df',dg',M,mn,eq,cap⟩:=mHq (unt η) (bHJ η) A
   t q top o y (u.trans k) (db.trans k) (v.trans k) (w.trans k) (z.trans k)
   (dg.trans k) (s.imp_right (fun h=>h.imp_right And.left)) n l j
 obtain⟨cn,es⟩:c≠0/\e.natDegree<=21:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using s
 apply jd9 η mn cn q es hp o dd' df' dg' eq cap
 ·simpa only[za,zb,zero_mul,zero_add] using l
 simpa only[za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using j
lemma fu1[IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)
 {e p a b c d f g:F[X]}{m:ℕ}
 (w:IsCoprime e p)(C:e≠0)(top:246<=max p.natDegree e.natDegree)
 (z:p.natDegree<=269)(y:e.natDegree<=269)(u:m<=22)
 (o:a.natDegree<=m)(db:b.natDegree<=m)(q:c.natDegree<=m)
 (r:d.natDegree<=m)(s:f.natDegree<=m)(dg:g.natDegree<=m)
 (n:a≠0\/b≠0\/(c≠0/\e.natDegree<=21))
 (l:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (k:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η akR*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 induction m generalizing a b c d f g with
 | zero=>
  by_cases j:bil a b c d f g
  ·exact wi η w C top z y u o db q r s dg n j l k
  unfold bil at j;push Not at j
  obtain⟨x,za,zb,zc,_,_,_,_⟩:=j
  obtain⟨_,_,_,ha⟩:=wb za o;obtain⟨_,_,_,hb⟩:=wb zb db;obtain⟨_,_,_,hc⟩:=wb zc q
  have v:0<0:=n.elim ha (fun h=>h.elim hb (fun t=>hc t.1));exact Nat.lt_irrefl 0 v
 | succ m ih=>
  by_cases j:bil a b c d f g
  ·exact wi η w C top z y u o db q r s dg n j l k
  unfold bil at j;push Not at j
  obtain⟨x,za,zb,zc,zd,zf,zg,_⟩:=j
  obtain⟨A,ea,ua,_⟩:=wb za o
  obtain⟨B,eb,ub,_⟩:=wb zb db
  obtain⟨C₀,ec,uc,_⟩:=wb zc q
  obtain⟨D,ed,ud,_⟩:=wb zd r
  obtain⟨V,ef,uf,_⟩:=wb zf s
  obtain⟨G,eg,ug,_⟩:=wb zg dg
  apply ih (Nat.le_of_succ_le u) ua ub uc ud uf ug
  ·rw[ea,eb,ec] at n
   exact n.imp right_ne_zero_of_mul (fun h=>h.imp right_ne_zero_of_mul (fun t=>⟨right_ne_zero_of_mul t.1,t.2⟩))
  ·apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,ef,eg] at l
   exact wo _ _ _ _ _ _ _ _ _ _ l
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x))
  rw[ea,eb,ec,ed,ef,eg] at k
  exact wn _ _ _ _ _ _ _ _ _ _ _ k
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end EarlierProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma fvn(η:BF64 →+* F)
 {e p a b c d f g:F[X]}
 (s:IsCoprime e p)(u:e≠0)(top:246<=max p.natDegree e.natDegree)
 (B:p.natDegree<=269)(z:e.natDegree<=269)
 (w:a.natDegree<=22)(db:b.natDegree<=22)(x:c.natDegree<=22)
 (y:d.natDegree<=22)(A:f.natDegree<=22)(dg:g.natDegree<=22)
 (v:a≠0\/b≠0\/(c≠0/\e.natDegree<=21))
 (o:(a*p^2+b*p*e+c*e^2)*linear η aph+(d*p^2+f*p*e+g*e^2)=0)
 (k:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η akR*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 let L:=AlgebraicClosure F
 let σ:=algebraMap F L
 let φ:F[X]→+*L[X]:=mapRingHom σ
 have l {a:F[X]}(n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n
 have j (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have q (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear
  rw[bsz]
  have r:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[r];simp[φ]
 apply fu1 (m:=22) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) (s.map φ) (l u) (by rwa[j,j]) (by rwa[j]) (by rwa[j])
   le_rfl (by rwa[j]) (by rwa[j]) (by rwa[j]) (by rwa[j]) (by rwa[j]) (by rwa[j])
 ·rw[j]
  exact v.imp l (fun h=>h.imp l (fun t=>⟨l t.1,t.2⟩))
 ·simpa only[map_add,map_mul,map_pow,map_zero,q] using congrArg φ o
 simpa only[map_add,map_mul,map_pow,q] using congrArg φ k
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end UnitMap67
section UnitProject67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wf{x y a r:F[X]}(b:IsCoprime y x)
 (dy:3272<y.natDegree)(c:a.natDegree<=3272)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have g:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra d
  exact(not_le.mpr dy) ((natDegree_le_of_dvd g d).trans c)
 have f:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e
 exact⟨z,(mul_eq_zero.mp e).resolve_right f⟩
private lemma wl{a b c d f x y:F[X]}(e:IsCoprime y x)
 (dy:3272<y.natDegree)
 (g:a.natDegree<=3272)(db:b.natDegree<=3272)(h:c.natDegree<=3272)
 (j:d.natDegree<=3272)(l:f.natDegree<=3272)
 (k:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain⟨za,z⟩:=wf (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) e dy g 4 (by linear_combination k)
 obtain⟨zb,z⟩:=wf (r:=c*x^2+d*x*y+f*y^2) e dy db 3 (by linear_combination z)
 obtain⟨zc,z⟩:=wf (r:=d*x+f*y) e dy h 2 (by linear_combination z)
 obtain⟨zd,zf⟩:=wf (r:=f) e dy j 1 (by linear_combination z)
 exact⟨za,zb,zc,zd,zf⟩
lemma eh4{A B C₀ D E G a b c d f g x y:F[X]}(H:IsCoprime y x)
 (top:3272<max x.natDegree y.natDegree)
 (o:A.natDegree<=1636)
 (p:B.natDegree<=1636)
 (e:C₀.natDegree<=1636)
 (q:D.natDegree<=1636)
 (r:E.natDegree<=1636)
 (s:G.natDegree<=1636)
 (t:a.natDegree<=1636)
 (db:b.natDegree<=1636)
 (v:c.natDegree<=1636)
 (w:d.natDegree<=1636)
 (C:f.natDegree<=1636)
 (dg:g.natDegree<=1636)
 (I:VT A B C₀ x y*VT d f g x y=VT D E G x y*VT a b c x y)(l:F[X]):
 VT A B C₀ l 1*VT d f g l 1=VT D E G l 1*VT a b c l 1:=by
 unfold VT at *
 let h:=(A*d)-(D*a)
 have J:h.natDegree<=3272:=by
  unfold h
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact(natDegree_mul_le.trans (Nat.add_le_add o w))
  ·exact(natDegree_mul_le.trans (Nat.add_le_add q t))
 let j:=(A*f+B*d)-(D*b+E*a)
 have M:j.natDegree<=3272:=by
  unfold j
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o C)) (natDegree_mul_le.trans (Nat.add_le_add p w))))
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q db)) (natDegree_mul_le.trans (Nat.add_le_add r t))))
 let k:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have N:k.natDegree<=3272:=by
  unfold k
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o dg)) (natDegree_mul_le.trans (Nat.add_le_add p C)))) (natDegree_mul_le.trans (Nat.add_le_add e w))))
  ·exact((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q v)) (natDegree_mul_le.trans (Nat.add_le_add r db)))) (natDegree_mul_le.trans (Nat.add_le_add s t))))
 let m:=(B*g+C₀*f)-(E*c+G*b)
 have O:m.natDegree<=3272:=by
  unfold m
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add p dg)) (natDegree_mul_le.trans (Nat.add_le_add e C))))
  ·exact((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add r v)) (natDegree_mul_le.trans (Nat.add_le_add s db))))
 let n:=(C₀*g)-(G*c)
 have P:n.natDegree<=3272:=by
  unfold n
  apply(natDegree_sub_le _ _).trans
  apply max_le
  ·exact(natDegree_mul_le.trans (Nat.add_le_add e dg))
  ·exact(natDegree_mul_le.trans (Nat.add_le_add s v))
 have z:h=0/\j=0/\k=0/\m=0/\n=0:=by
  rcases lt_max_iff.mp top with u|u
  ·obtain⟨z4,z3,z2,z1,z0⟩:=wl H.symm u P O N M J (by
    unfold h j k m n
    linear_combination I)
   exact⟨z0,z1,z2,z3,z4⟩
  apply wl H u J M N O P
  unfold h j k m n
  linear_combination I
 obtain⟨z0,z1,z2,z3,z4⟩:=z
 unfold h at z0
 unfold j at z1
 unfold k at z2
 unfold m at z3
 unfold n at z4
 linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private lemma we(i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n
 rw[coeff_residue,coeff_mul,coeff_mul]
 split_ifs with h
 ·apply Finset.sum_congr rfl
  rintro⟨u,v⟩ mem
  have a:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^64).coeff v=0
  ·rw[z,mul_zero,mul_zero]
  obtain⟨k,hk,_⟩:=uiL q 6 v z
  norm_num at hk
  rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro⟨u,v⟩ mem
 have a:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^64).coeff v=0
 ·rw[z,mul_zero]
 obtain⟨k,hk,_⟩:=uiL q 6 v z
 norm_num at hk
 rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private lemma wp[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain⟨a,ea⟩:=hp
  obtain⟨b,eb⟩:=hq
  exact⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases e:n%64=i
  ·have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    ·subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c
   have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6
   refine⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine⟨0,?_⟩
  rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  ·subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma wc[PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain⟨q,e⟩:=wp i p
 refine⟨q,e,?_⟩
 by_cases zero:q=0
 ·simp[zero]
 have a:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j b
  simp[coeff_residue,coeff_eq_zero_of_natDegree_lt b]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at a
 omega
private lemma wj{A B C₀ a b c:F[X]}{i:ℕ}(p e:F[X])
 (d:residue 64 i A=Polynomial.X^i*a^64)
 (f:residue 64 i B=Polynomial.X^i*b^64)
 (g:residue 64 i C₀=Polynomial.X^i*c^64):
 residue 64 i (VT A B C₀ (p^64) (e^64))=Polynomial.X^i*(VT a b c p e)^64:=by
 unfold VT
 rw[residue_add,residue_add,<-pow_mul,<-pow_mul,show (64*2:ℕ)=2*64 by decide,
   pow_mul,pow_mul,we,we,we,we,d,f,g]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma wm(a b c p e:F[X]):
 (VT a b c p e)^64=VT (a^64) (b^64) (c^64) (p^64) (e^64):=by
 unfold VT
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma wh{A B:F[X]}(b:A≠0\/B≠0):
 ∃ i:ℕ,residue 64 i A≠0\/residue 64 i B≠0:=by
 have a (x:F[X])(nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases b with h|h
 ·exact⟨_,Or.inl (a _ h)⟩
 exact⟨_,Or.inr (a _ h)⟩
lemma ftV[PerfectRing F 2](η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}
 (W:A.natDegree<=1409)(dB:B.natDegree<=1409)(dC:C₀.natDegree<=1409)
 (dD:D.natDegree<=1409)(dE:E.natDegree<=1409)(dG:G.natDegree<=1441)
 (S:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=21))(P:p.natDegree<=269)(m:e.natDegree<=269)(j:246<=max p.natDegree e.natDegree)
 (Q:e≠0)(J:IsCoprime (e^64) (p^64))
 (top:3272<max (p^64).natDegree (e^64).natDegree)
 (r:VT A B C₀ (linear η ueg) 1≠0)
 (H:VT A B C₀ (p^64) (e^64)*(linear η aph)^64+VT D E G (p^64) (e^64)=0)
 (x:p*VT A B C₀ (linear η ueg) 1=
  e*((linear η akR)*VT A B C₀ (linear η ueg) 1+VT D E G (linear η ueg) 1)):False:=by
 obtain⟨i,hi⟩:∃i:ℕ,residue 64 i A≠0\/residue 64 i B≠0\/(residue 64 i C₀≠0/\e.natDegree<=21):=by
  rcases S with a|b|⟨c,M⟩
  ·obtain⟨i,h⟩:=wh (B:=B) (.inl a)
   exact⟨i,h.imp_right Or.inl⟩
  ·obtain⟨i,h⟩:=wh (A:=A) (.inr b)
   exact⟨i,h.imp_right Or.inl⟩
  obtain⟨i,h⟩:=wh (A:=C₀) (B:=C₀) (.inl c)
  exact⟨i,h.elim (fun t=>.inr (.inr ⟨t,M⟩)) (fun t=>.inr (.inr ⟨t,M⟩))⟩
 obtain⟨a,ea,da⟩:=wc i A
 obtain⟨b,eb,db⟩:=wc i B
 obtain⟨c,ec,dc⟩:=wc i C₀
 obtain⟨d,ed,dd⟩:=wc i D
 obtain⟨f,ef,df⟩:=wc i E
 obtain⟨g,eg,dg⟩:=wc i G
 let h:=linear η aph
 let y:=linear η akR
 let l:=linear η ueg
 have s:VT a b c p e*h+VT d f g p e=0:=by
  have q:=congrArg (residue 64 i) H
  have U:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,we,wj _ _ ea eb ec,wj _ _ ed ef eg,U,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^6)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have O:=congrArg (fun z:F[X]=>z^(2^6)) s
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide,
     wm,wm] at O
 let N:=VT (a^64) (b^64) (c^64) l 1
 let T:=VT (d^64) (f^64) (g^64) l 1
 have I:VT A B C₀ l 1*T=VT D E G l 1*N:=by
  apply eh4 J top oT oT oT oT oT oT
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change VT A B C₀ (p^64) (e^64)*h^64+VT D E G (p^64) (e^64)=0 at H
  linear_combination VT A B C₀ (p^64) (e^64)*O-VT (a^64) (b^64) (c^64) (p^64) (e^64)*H
 have o:p*N=e*(y*N+T):=by
  change p*VT A B C₀ l 1=e*(y*VT A B C₀ l 1+VT D E G l 1) at x
  apply mul_left_cancel₀ r
  change VT A B C₀ l 1*_=VT A B C₀ l 1*_
  linear_combination N*x-e*I
 have R:a≠0\/b≠0\/(c≠0/\e.natDegree<=21):=by
  rcases hi with u|v|⟨w,V⟩
  ·exact .inl (by intro C;apply u;simp[ea,C])
  ·exact .inr (.inl (by intro C;apply v;simp[eb,C]))
  exact .inr (.inr ⟨by intro C;apply w;simp[ec,C],V⟩)
 have k:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp J
 apply fvn (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η k Q j P m
   oT oT oT oT oT oT R s
 simpa only[N,T,VT,mul_one,one_pow] using o
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end UnitProject67
section UnitLayer67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.A67
open Polynomial Fq J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma wk{h x y:F[X]}(d:h.natDegree=32768)(dy:y.natDegree<=19000)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
private lemma wg{a b u v:F[X]}(g:u≠0)(d:IsCoprime u v)
 (du:1345<u.natDegree)(db:b.natDegree<=1345)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=d.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra c
  exact(not_le.mpr du) ((natDegree_le_of_dvd f c).trans db)
 rw[z,zero_mul,add_zero] at e
 exact⟨(mul_eq_zero.mp e).resolve_right g,z⟩
private lemma wq{A B C₀ D E G p e u:F[X]} [PerfectRing F 2](η:BF64 →+* F)
 (M:e≠0)(s:IsCoprime (e^64) (p^64))
 (top:3272<max (p^64).natDegree (e^64).natDegree)
 (q:u=linear η ueg*e^64+p^64)
 (n:A.natDegree<=1345)(o:B.natDegree<=1345)(t:C₀.natDegree<=1345)
 (v:D.natDegree<=1345)(w:E.natDegree<=1345)(x:G.natDegree<=1345)
 (N:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=21))(I:p.natDegree<=269)(j:e.natDegree<=269)(g:246<=max p.natDegree e.natDegree)(r:C₀≠0)
 (k:linear η ujv*VT A B C₀ u (e^64)+VT D E G u (e^64)=0)
 (m:p*C₀=e*G):False:=by
 let y:=linear η akR
 let h:=linear η aph
 let l:=linear η ueg
 have S:y.natDegree<=32:=ujC η akR 5 oQ
 have Q:l.natDegree<=32:=ujC η ueg 5 oQ
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have d (a b c:F[X])(da:a.natDegree<=1345)(db:b.natDegree<=1345)(dc:c.natDegree<=1345):
    (a*l^2+b*l+c).natDegree<=1409:=by
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) oT
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have J:V.natDegree<=1409:=d A B C₀ n o t
 have R:W.natDegree<=1409:=d D E G v w x
 have z:(D+A*y).natDegree<=1409:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have C:(E+B*y).natDegree<=1409:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have H:(W+V*y).natDegree<=1441:=(natDegree_add_le _ _).trans
  (max_le oT (natDegree_mul_le.trans oT))
 have f:VT A B V l 1=C₀:=by
  unfold VT V
  ring_nf
  simp[CharTwo.two_eq_zero]
 apply ftV η (by exact n.trans oQ) (by exact o.trans oQ)
  J z C H (by by_cases O:A=0<;>by_cases P:B=0<;>simp[V,O,P] at N ⊢<;>tauto) I j g M s top
 ·exact f.symm ▸ r
 ·rw[bdT η] at k
  change (y+h^64)*VT A B C₀ u (e^64)+VT D E G u (e^64)=0 at k
  change u=l*e^64+p^64 at q
  rw[q] at k
  change VT A B V (p^64) (e^64)*h^64+VT (D+A*y) (E+B*y) (W+V*y) (p^64) (e^64)=0
  unfold VT at *
  rw[CharTwo.add_sq] at k
  unfold W V
  linear_combination k
 ·change p*VT A B V l 1=e*(y*VT A B V l 1+VT (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[f]
  unfold VT V W
  linear_combination (norm:=(ring_nf;simp[CharTwo.two_eq_zero])) m
lemma foa[PerfectRing F 2](η:BF64 →+* F){S:Source F}{p A B C₀ D E G:F[X]}
 (f:Frame S 64 32768 (linear η ujv) (linear η ueg) p)
 (N:15776<=S.U.natDegree)(M:S.U.natDegree<=17216)
 (C:A.natDegree<=1345)(m:B.natDegree<=1345)(H:C₀.natDegree<=1345)
 (n:D.natDegree<=1345)(l:E.natDegree<=1345)(o:G.natDegree<=1345)
 (b:linear η ujv*VT A B C₀ S.U (S.e^S.ℓ)+VT D E G S.U (S.e^S.ℓ)=0)
 (c:p*C₀=S.e*G):
 A=0/\B=0/\C₀=0/\D=0/\E=0/\G=0:=by
 let h:=linear η ujv
 let u:=S.U
 let v:=S.e^S.ℓ
 have s:v≠0:=pow_ne_zero _ f.en
 have J:v.natDegree=64*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 have q:h.natDegree=32768:=Kt η ujv 15 oQ (by decide+kernel)
 change h*VT A B C₀ u v+VT D E G u v=0 at b
 by_cases z:C₀=0
 ·have x:G=0:=by rw[z,mul_zero] at c;exact(mul_eq_zero.mp c.symm).resolve_left f.en
  have d:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold VT at b
   rw[z,x] at b
   linear_combination b
  have k:(D*u+E*v).natDegree<=19000:=by
   apply(natDegree_add_le _ _).trans
   apply max_le<;>apply natDegree_mul_le.trans<;>unfold u at *<;>omega
  obtain⟨wa,wd⟩:=wk q k d
  obtain⟨za,zb⟩:=wg f.un f.redU oT m wa
  obtain⟨zd,ze⟩:=wg f.un f.redU oT l wd
  exact⟨za,zb,z,zd,ze,x⟩
 have j:A≠0\/B≠0\/(C₀≠0/\S.e.natDegree<=21):=by
  by_cases I:S.e.natDegree<=21
  ·exact .inr (.inr ⟨z,I⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! j
  unfold VT at b
  rw[j.1,j.2] at b
  have d:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination b
  have g:1345<v.natDegree:=by omega
  obtain⟨w,zd⟩:=wg s f.redU.symm.pow_right g n
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact d)
  obtain⟨r,_⟩:=wg s f.redU.symm g l w
  exact z (wk q (o.trans oQ) r).1
 exfalso
 have y:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:3272<max (p^64).natDegree (S.e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply wq (u:=S.U) η f.en y top (by simpa only[f.len] using f.eu)
  C m H n l o j oT oT oT z _ c
 unfold v at b
 rwa[f.len] at b
end
end ProximityPrize.SubmissionBinaryLower.DE.A67
end EarlierProof
set_option maxHeartbeats 5400000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
open Fq J65 A67
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK ujv
local notation "loK" => linear ηK ueg
private lemma wr(f:Frame S 64 32768 hiK loK p)
 (A:15776<=S.U.natDegree)(u:S.U.natDegree<=17216)
 (o:max S.e.natDegree p.natDegree<=269)
 {B:ℕ}(c:269+1345<=B)(D:¬Witness S B)
 (w:Fin 3->Bool->K[X])(d:∀j i,(w j i).natDegree<=1345)
 (g:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at g
 rw[Fin.sum_univ_three] at g
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at g
 have k:S.U∣w 2 true+hiK*w 2 false:=by
  apply(f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩
  change _*v^2=_
  linear_combination g
 have l:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true
  let b:=w 2 false
  have q:=d 2 true
  have r:=d 2 false
  change a.natDegree<=1345 at q
  change b.natDegree<=1345 at r
  change S.U∣a+hiK*b at k
  have g:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have h:S.e*a-p*b=0:=by
   by_contra C
   apply D
   apply f.witness
   refine⟨1,by decide,_,C,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans o) q).trans c))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans o) r).trans c))))
   intro R _ _ σ x y nil s t _
   rw[pow_one] at nil
   rw[nil,add_zero,g]
   obtain⟨z,hz⟩:=k
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,s,t,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp h).symm
 have m:hiK*VT (w 0 false) (w 1 false) (w 2 false) S.U v+
   VT (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold VT
  linear_combination g
 obtain⟨z0,z1,z2,z3,z4,z5⟩:=foa ηK f A u (d 0 false) (d 1 false) (d 2 false)
   (d 0 true) (d 1 true) (d 2 true) m l
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5
lemma Frame.drT(f:Frame S 64 32768 hiK loK p)
 (lo:15776<=S.U.natDegree)(F:S.U.natDegree<=17216)
 (k n c r B:ℕ)(N:k<=1345)(O:n=2)(M:c<=269)
 (d:max S.e.natDegree p.natDegree<=c)
 (a:269+1345<=B)(m:0<r)(wa:r<=64)
 (high:32768+k+n*S.U.natDegree<(B+1)*r)
 (b:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have T:(hiK).natDegree=32768:=Kt ηK ujv 15 oQ (by decide+kernel)
 by_contra o
 have G:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans d),?_⟩
  intro R _ _ σ x y nil h Q V
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have J:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ d
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil h Q V
  rw[f.ej,eval₂_add,eval₂_mul] at h
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination h
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have D:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact G;exact J
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have s:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact T.le
  have A:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add s (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add A ((Nat.add_le_add (Nat.mul_le_mul_left _ D) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have l (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have P (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have q:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[P] at q
  subst n
  have z:=wr f lo F (d.trans M) a o w
   (fun _ _=>(arF _).trans N) q
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using b
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top l (by rwa[f.len]) nc
 exact o (f.witness ⟨r,m,g,gn,dg.trans_lt high,hg⟩)
end
end ProximityPrize.SubmissionBinaryLower.DE
end UnitLayer67
section UnitJointMain67
set_option maxHeartbeats 580000
set_option maxRecDepth 5800
namespace ProximityPrize.SubmissionBinaryLower.DE
open Polynomial
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
noncomputable section
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
variable {S:Source K}{P D:ℕ}{h l p:K[X]}
lemma Frame.u0e(f:Frame S P D h l p)
    (V:h.natDegree=D)(c k n r B:ℕ)
    (Q:max S.e.natDegree p.natDegree<=c)
    (o:k<S.U.natDegree)(G:k+n*S.U.natDegree<D)
    (O:0<r)(wa:r<=P)
    (high:D+k+n*S.U.natDegree<(B+1)*r)
    (m:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have e0:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans Q),?_⟩
  intro R _ _ σ x y nil J hU he
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have e1:GQ S 1 0 c h:=by
  refine⟨OX S.e*C h-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ Q
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil J hU he
  rw[f.ej,eval₂_add,eval₂_mul] at J
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination J
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have T:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=D+k+n*S.U.natDegree:=by
  have W:(pick (1:K[X]) h z.2.1).natDegree<=D:=by unfold pick;split;simp;exact V.le
  have F:(H z.2).natDegree<=D+k:=natDegree_mul_le.trans
    (Nat.add_le_add W (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add F ((Nat.add_le_add (Nat.mul_le_mul_left _ T) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have M (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let b (i:Bool)(j:Fin (n+1)):=row (fun z:Fin (k+1)=>u (j,i,z))
  let a (i:Bool):=∑j:Fin (n+1),b i j*v^j.val*S.U^(n-j.val)
  have db (i:Bool):(a i).natDegree<D:=by
   apply lt_of_le_of_lt _ G
   apply natDegree_sum_le_of_forall_le
   intro j _
   apply natDegree_mul_le.trans
   apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[add_assoc,natDegree_pow,show (S.U^(n-j.val)).natDegree=(n-j.val)*S.U.natDegree by rw[natDegree_pow]]
   refine Nat.add_le_add (arF _) ((Nat.add_le_add (Nat.mul_le_mul_left _ T) le_rfl).trans ?_)
   rw[<-add_mul,Nat.add_sub_of_le (show j.val<=n by omega)]
  have d (i:Bool)(zero:a i=0):∀j,b i j=0:=by
   refine uk4.b2b f.un f.redU n (b i) ?_ zero
   intro j w
   by_contra N
   exact(not_le.mpr o) ((natDegree_le_of_dvd w N).trans (arF _))
  intro zero
  have A:a true+h*a false=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   unfold a
   rw[Finset.mul_sum,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro j _
   have q:(∑i:I,C (u (j,i))*H i)=b true j+h*b false j:=by
    change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,b,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[<-mul_assoc h (b false j*v^j.val),<-mul_assoc h (b false j),
    <-add_mul,<-add_mul,<-q,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:a false=0:=by
   by_contra N
   have hn:h≠0:=by intro zero;rw[zero,natDegree_zero] at V;omega
   have s:=natDegree_mul hn N
   rw[eq_neg_of_add_eq_zero_right A,natDegree_neg] at s
   have:=db true
   omega
  rw[z,mul_zero,add_zero] at A
  apply ne
  funext ⟨j,i,t⟩
  cases i
  ·exact row_zero _ (d false z j) t
  exact row_zero _ (d true A j) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using m
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top M (by rwa[f.len]) nc
 exact f.witness ⟨r,O,g,gn,dg.trans_lt high,hg⟩
lemma Frame.meG(f:Frame S 64 32768 h l p)(j:h.natDegree=32768)
  (a:S.U.Separable)(q:17248<=S.U.natDegree)(o:S.U.natDegree<=31000):
  ∃ M:ℕ,Witness S M/\576*M<=2097152+265*S.U.natDegree:=by
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top
 let c:=S.U.natDegree/64
 have g:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have n:269<=c/\64*c<=S.U.natDegree/\S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=(32768+S.U.natDegree+3*c)/3
 have m:=f.witness (f.u8T j 1 c (3*c) 3 M g oT oT
    oQ oQ (by unfold M;omega) oT)
 let k:=49*c/43
 let N:=(32768+k+45*S.U.natDegree)/49
 have b:=f.ujm a j m c k 45 49 N g
   (by unfold M k;omega) (by unfold N k;omega) oQ oQ
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have d:=f.ujm a j b c (2*c) 30 40 R g
   (by unfold N k;omega) (by unfold R;omega) oQ oQ
   (by unfold R;omega) oT
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have last:=f.ujm a j d c (9*c) 4 9 T g
   (by unfold R;omega) (by unfold T;omega) oQ oQ
   (by unfold T;omega) oT
 exact⟨T,last,by unfold T;omega⟩
end
end ProximityPrize.SubmissionBinaryLower.DE
section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.DE
open Fq Polynomial ubl lY Fl ubQ jZ
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] jF
variable {D:kA}{s:pX D}{p q:K[X]}{R T:E}
lemma lZh(A:CQ s p q R T)
  (B:PG (C A.eta) (C A.gamma) A.nu jF A.lU.next A.Q)
  (J e:K[X])(u:J≠0)(o:e≠0)
  (r:A.tA B=J^(2^4))(n:B.den=e^(2^4))
  (num:2^4*J.natDegree=524288+B.den.natDegree)
  (d:Finset L):
  let U:=Kr (C A.eta) B.num B.den
  31000<=(U.natDegree:ℤ) \/
    320*Sw (A.tA B) U d<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=12032 \/
       576*Sw (A.tA B) U d<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e u o r n num d ueg ujv 32768
  oQ (Kt emb ueg 5 oQ (by decide+kernel)) b9U
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M->Sw (A.tA B) U d<=(M:ℤ) at bound
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases v:31000<=S.U.natDegree
 ·left;omega
 right
 have l:(linear emb ujv).natDegree=32768:=Kt emb ujv 15 oQ (by decide+kernel)
 by_cases k:17248<=S.U.natDegree
 ·obtain⟨M,hM,MS⟩:=f.meG l sep k oT
  have:=bound M hM
  omega
 let c:=S.U.natDegree/64
 let M:=(32768+5*c+2*S.U.natDegree)/5
 have g:Witness S M:=by
  by_cases m:15776<=S.U.natDegree
  ·exact f.drT m oT (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by unfold M;omega) oQ oQ (by unfold M;omega) oT
  exact f.u0e l c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   oQ oQ (by unfold M;omega) oT
 have j:=bound _ g
 by_cases done:S.U.natDegree<=12032
 ·unfold M c at j;omega
 let B:=(32768+2*c+30*S.U.natDegree)/40
 have b:=f.ujm sep l g c (2*c) 30 40 B
   (by unfold c;omega) (by unfold M c;omega) (by unfold B c;omega)
   oQ oQ (by unfold B;omega) oT
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have next:=f.ujm sep l b c (9*c) 4 9 T
   (by unfold c;omega) (by unfold B c;omega) (by unfold T c;omega)
   oQ oQ (by unfold T;omega) oT
 have h:=bound T next
 unfold T c at h
 unfold M c at j
 omega
