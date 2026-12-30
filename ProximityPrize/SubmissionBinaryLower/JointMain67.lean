import ProximityPrize.SubmissionBinaryLower.Squeeze67
import ProximityPrize.SubmissionBinaryLower.Unit67
import ProximityPrize.SubmissionBinaryLower.JQuart65
import ProximityPrize.SubmissionBinaryLower.Z45OuterExteriorJetCap1_6430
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
private lemma unU {m:ℕ} {a:F[X]} {x:F}(u:a.eval x=0)(d:a.natDegree<=m):
 ∃r:F[X],a=(Polynomial.X-C x)*r /\ r.natDegree<=m-1 /\ (a≠0->0<m):=by
 obtain ⟨r,e⟩:=dvd_iff_isRoot.mpr (show a.IsRoot x from u);refine ⟨r,e,?_⟩
 by_cases b:r=0
 .simp [b] at e
  simp [b,e]
 rw[e,natDegree_mul (X_sub_C_ne_zero x) b,natDegree_X_sub_C] at d;exact ⟨by omega,fun _=>by omega⟩
lemma uAkh [IsAlgClosed F] [PerfectRing F 2](η:BF64 →+* F)
 {e p a b c d f g:F[X]} {m:ℕ}(z:IsCoprime e p)(y:e≠0)(top:246<=max p.natDegree e.natDegree)(w:p.natDegree<=269)(de:e.natDegree<=269)(i:m<=22)(n:a.natDegree<=m)(db:b.natDegree<=m)(o:c.natDegree<=m)(q:d.natDegree<=m)(s:f.natDegree<=m)(v:g.natDegree<=m)(k:a≠0\/b≠0\/(c≠0/\e.natDegree<=21))(l:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)(j:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η rowY*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 induction m using Nat.strong_induction_on generalizing a b c d f g with
 | ind m ih=>
  by_cases prim:Prim67 a b c d f g
  .have dl:∀x:F,(derivative (linear η ueg)).eval x≠0:=by
    obtain ⟨r,nr,eq⟩:=u1v η;intro x;rw[eq,eval_C];exact nr
   obtain ⟨za,zb,hp,dd',df',dg',M,mn,eq,cap⟩:=uDdp (unt η) (degH67 η) dl
     z y top w de (n.trans i) (db.trans i) (o.trans i) (q.trans i) (s.trans i)
     (v.trans i) (k.imp_right (fun h=> h.imp_right And.left)) prim l j
   obtain ⟨cn,es⟩:c≠0/\e.natDegree<=21:=by simpa only[za,zb,ne_eq,not_true_eq_false,false_or] using k
   apply unit67 η mn cn y es hp w dd' df' dg' eq cap
   .simpa only[za,zb,zero_mul,zero_add] using l
   simpa only[za,zb,zero_pow (by decide:(64:ℕ)≠0),zero_mul,zero_add] using j
  unfold Prim67 at prim
  push Not at prim
  obtain ⟨x,za,zb,zc,zd,zf,zg,_⟩:=prim;obtain ⟨A,ea,ua,ha⟩:=unU za n;obtain ⟨B,eb,ub,hb⟩:=unU zb db;obtain ⟨C₀,ec,uc,hc⟩:=unU zc o;obtain ⟨D,ed,ud,_⟩:=unU zd q;obtain ⟨V,ef,uf,_⟩:=unU zf s;obtain ⟨G,eg,ug,_⟩:=unU zg v;have aa:0<m:=k.elim ha (fun h=>h.elim hb (fun t=>hc t.1))
  apply ih (m-1) (by omega) (by omega) ua ub uc ud uf ug
  .rw[ea,eb,ec] at k
   exact k.imp right_ne_zero_of_mul (fun h=>h.imp right_ne_zero_of_mul (fun t=>⟨right_ne_zero_of_mul t.1,t.2⟩))
  .apply mul_left_cancel₀ (X_sub_C_ne_zero x)
   rw[ea,eb,ec,ed,ef,eg] at l;linear_combination l
  apply mul_left_cancel₀ (pow_ne_zero 64 (X_sub_C_ne_zero x));rw[ea,eb,ec,ed,ef,eg] at j;simp only[mul_pow] at j;linear_combination j
end
end ProximityPrize.SubmissionBinaryLower.ucG.A67
end EarlierProof
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.A67
open Polynomial ucw
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
lemma uAlB (η:BF64 →+* F)
 {e p a b c d f g:F[X]}(r:IsCoprime e p)(s:e≠0)(top:246<=max p.natDegree e.natDegree)(dp:p.natDegree<=269)(z:e.natDegree<=269)(w:a.natDegree<=22)(db:b.natDegree<=22)(x:c.natDegree<=22)(y:d.natDegree<=22)(df:f.natDegree<=22)(dg:g.natDegree<=22)(v:a≠0\/b≠0\/(c≠0/\e.natDegree<=21))(o:(a*p^2+b*p*e+c*e^2)*linear η rowH+(d*p^2+f*p*e+g*e^2)=0)(l:p*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)=
  e*(linear η rowY*(a^64*(linear η ueg)^2+b^64*linear η ueg+c^64)+
  (d^64*(linear η ueg)^2+f^64*linear η ueg+g^64))):False:=by
 let L:=AlgebraicClosure F;let σ:=algebraMap F L;let φ:F[X]→+*L[X]:=mapRingHom σ;have j {a:F[X]} (n:a≠0):φ a≠0:=(Polynomial.map_ne_zero_iff σ.injective).mpr n;have i (a:F[X]):(φ a).natDegree=a.natDegree:=natDegree_map σ
 have k (hs:List BF64):φ (linear η hs)=linear (σ.comp η) hs:=by
  unfold linear;rw[leval_map];have q:φ.comp (C.comp η)=C.comp (σ.comp η):=by ext t;simp[φ]
  rw[q];simp[φ]
 apply uAkh (m:=22) (a:=φ a) (b:=φ b) (c:=φ c) (d:=φ d) (f:=φ f) (g:=φ g)
   (σ.comp η) (r.map φ) (j s) (by rwa[i,i]) (by rwa[i]) (by rwa[i])
   le_rfl (by rwa[i]) (by rwa[i]) (by rwa[i]) (by rwa[i]) (by rwa[i]) (by rwa[i])
 .rw[i]
  exact v.imp j (fun h=>h.imp j (fun t=>⟨j t.1,t.2⟩))
 .simpa only[map_add,map_mul,map_pow,map_zero,k] using congrArg φ o
 simpa only[map_add,map_mul,map_pow,k] using congrArg φ l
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
private lemma lift67 {x y a r:F[X]}(b:IsCoprime y x)(dy:3272<y.natDegree)(c:a.natDegree<=3272)(k:ℕ)(e:a*x^k+r*y=0):
 a=0/\r=0:=by
 have w:y∣a*x^k:=⟨-r,by linear_combination e⟩
 have wa:y∣a:=(b.pow_right).dvd_of_dvd_mul_right w
 have z:a=0:=by
  by_contra ne
  exact (not_le.mpr dy) ((natDegree_le_of_dvd wa ne).trans c)
 have d:y≠0:=by intro q;rw[q,natDegree_zero] at dy;omega
 rw[z,zero_mul,zero_add] at e;exact ⟨z,(mul_eq_zero.mp e).resolve_right d⟩
private lemma uAD8 {a b c d f x y:F[X]}(e:IsCoprime y x)(dy:3272<y.natDegree)(g:a.natDegree<=3272)(db:b.natDegree<=3272)(h:c.natDegree<=3272)(i:d.natDegree<=3272)(k:f.natDegree<=3272)(j:a*x^4+b*x^3*y+c*x^2*y^2+d*x*y^3+f*y^4=0):
 a=0/\b=0/\c=0/\d=0/\f=0:=by
 obtain ⟨za,z⟩:=lift67 (r:=b*x^3+c*x^2*y+d*x*y^2+f*y^3) e dy g 4 (by linear_combination j)
 obtain ⟨zb,z⟩:=lift67 (r:=c*x^2+d*x*y+f*y^2) e dy db 3 (by linear_combination z)
 obtain ⟨zc,z⟩:=lift67 (r:=d*x+f*y) e dy h 2 (by linear_combination z)
 obtain ⟨zd,zf⟩:=lift67 (r:=f) e dy i 1 (by linear_combination z)
 exact ⟨za,zb,zc,zd,zf⟩
lemma uAXP {A B C₀ D E G a b c d f g x y:F[X]}(cp:IsCoprime y x)(top:3272<max x.natDegree y.natDegree)(n:A.natDegree<=1636)(o:B.natDegree<=1636)(m:C₀.natDegree<=1636)(p:D.natDegree<=1636)(q:E.natDegree<=1636)(r:G.natDegree<=1636)(s:a.natDegree<=1636)(db:b.natDegree<=1636)(t:c.natDegree<=1636)(v:d.natDegree<=1636)(w:f.natDegree<=1636)(dg:g.natDegree<=1636)(eq:form65 A B C₀ x y*form65 d f g x y=form65 D E G x y*form65 a b c x y)(l:F[X]):
 form65 A B C₀ l 1*form65 d f g l 1=form65 D E G l 1*form65 a b c l 1:=by
 unfold form65 at *;let e:=(A*d)-(D*a)
 have h0:e.natDegree<=3272:=by
  unfold e;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add n v))
  .exact (natDegree_mul_le.trans (Nat.add_le_add p s))
 let h:=(A*f+B*d)-(D*b+E*a)
 have h1:h.natDegree<=3272:=by
  unfold h;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add n w)) (natDegree_mul_le.trans (Nat.add_le_add o v))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add p db)) (natDegree_mul_le.trans (Nat.add_le_add q s))))
 let i:=(A*g+B*f+C₀*d)-(D*c+E*b+G*a)
 have h2:i.natDegree<=3272:=by
  unfold i;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add n dg)) (natDegree_mul_le.trans (Nat.add_le_add o w)))) (natDegree_mul_le.trans (Nat.add_le_add m v))))
  .exact ((natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add p t)) (natDegree_mul_le.trans (Nat.add_le_add q db)))) (natDegree_mul_le.trans (Nat.add_le_add r s))))
 let j:=(B*g+C₀*f)-(E*c+G*b)
 have h3:j.natDegree<=3272:=by
  unfold j;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add o dg)) (natDegree_mul_le.trans (Nat.add_le_add m w))))
  .exact ((natDegree_add_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add q t)) (natDegree_mul_le.trans (Nat.add_le_add r db))))
 let k:=(C₀*g)-(G*c)
 have h4:k.natDegree<=3272:=by
  unfold k;apply (natDegree_sub_le _ _).trans;apply max_le
  .exact (natDegree_mul_le.trans (Nat.add_le_add m dg))
  .exact (natDegree_mul_le.trans (Nat.add_le_add r t))
 have z:e=0/\h=0/\i=0/\j=0/\k=0:=by
  rcases lt_max_iff.mp top with u|u
  .obtain ⟨z4,z3,z2,z1,z0⟩:=uAD8 cp.symm u h4 h3 h2 h1 h0 (by
    unfold e h i j k;linear_combination eq)
   exact ⟨z0,z1,z2,z3,z4⟩
  apply uAD8 cp u h0 h1 h2 h3 h4;unfold e h i j k;linear_combination eq
 obtain ⟨z0,z1,z2,z3,z4⟩:=z;unfold e at z0;unfold h at z1;unfold i at z2;unfold j at z3;unfold k at z4;linear_combination l^4*z0+l^3*z1+l^2*z2+l*z3+z4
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
private lemma filterMul (i:ℕ)(p q:F[X]):
  residue 64 i (p*q^64)=residue 64 i p*q^64:=by
 ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
  by_cases z:(q^64).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 6 v z;norm_num at hk;rw[coeff_residue,ite_eq_left (show u%64=i by omega)]
 symm
 apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
 by_cases z:(q^64).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 6 v z;norm_num at hk;rw[coeff_residue,ite_eq_right (show u%64≠i by omega),zero_mul]
private lemma rootAux [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a+b,by rw[residue_add,ea,eb,show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%64=i
  .have h:residue 64 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[6]) c;have d:z^64=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 6;refine ⟨C z*Polynomial.X^(n/64),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/64*64=n by omega]
  refine ⟨0,?_⟩;rw[zero_pow (by decide:(64:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 64 i p=Polynomial.X^i*q^64/\64*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p;refine ⟨q,e,?_⟩
 by_cases a:q=0
 .simp[a]
 have bound:(residue 64 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private lemma project {A B C₀ a b c:F[X]} {i:ℕ}(p e:F[X])(d:residue 64 i A=Polynomial.X^i*a^64)(f:residue 64 i B=Polynomial.X^i*b^64)(g:residue 64 i C₀=Polynomial.X^i*c^64):
 residue 64 i (form65 A B C₀ (p^64) (e^64))=Polynomial.X^i*(form65 a b c p e)^64:=by
 unfold form65
 rw[residue_add,residue_add,<-pow_mul,<-pow_mul,show (64*2:ℕ)=2*64 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,d,f,g]
 rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma uAHX (a b c p e:F[X]):
 (form65 a b c p e)^64=form65 (a^64) (b^64) (c^64) (p^64) (e^64):=by
 unfold form65;rw[show (64:ℕ)=2^6 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma uvW {A B:F[X]}(b:A≠0\/B≠0):
 ∃ i:ℕ,residue 64 i A≠0\/residue 64 i B≠0:=by
 have a (x:F[X]) (nx:x≠0):residue 64 (x.natDegree%64) x≠0:=by
  intro z;have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w;exact leadingCoeff_ne_zero.mpr nx w
 rcases b with h|h
 .exact ⟨_,Or.inl (a _ h)⟩
 exact ⟨_,Or.inr (a _ h)⟩
lemma uAiS [PerfectRing F 2](η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}(dA:A.natDegree<=1409)(dB:B.natDegree<=1409)(dC:C₀.natDegree<=1409)(dD:D.natDegree<=1409)(dE:E.natDegree<=1409)(dG:G.natDegree<=1441)(nz:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=21))(dp:p.natDegree<=269)(x:e.natDegree<=269)(r:246<=max p.natDegree e.natDegree)(en:e≠0)(o:IsCoprime (e^64) (p^64))(top:3272<max (p^64).natDegree (e^64).natDegree)(ab:form65 A B C₀ (linear η ueg) 1≠0)(j:form65 A B C₀ (p^64) (e^64)*(linear η rowH)^64+form65 D E G (p^64) (e^64)=0)(m:p*form65 A B C₀ (linear η ueg) 1=
  e*((linear η rowY)*form65 A B C₀ (linear η ueg) 1+form65 D E G (linear η ueg) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 64 i A≠0 \/ residue 64 i B≠0 \/ (residue 64 i C₀≠0/\e.natDegree<=21):=by
  rcases nz with a|b|⟨c,de⟩
  .obtain ⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact ⟨i,h.imp_right Or.inl⟩
  .obtain ⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact ⟨i,h.imp_right Or.inl⟩
  obtain ⟨i,h⟩:=uvW (A:=C₀) (B:=C₀) (.inl c);exact ⟨i,h.elim (fun t=>.inr (.inr ⟨t,de⟩)) (fun t=>.inr (.inr ⟨t,de⟩))⟩
 obtain ⟨a,ea,da⟩:=root i A;obtain ⟨b,eb,db⟩:=root i B;obtain ⟨c,ec,dc⟩:=root i C₀;obtain ⟨d,ed,dd⟩:=root i D;obtain ⟨f,ef,df⟩:=root i E;obtain ⟨g,eg,dg⟩:=root i G;let h:=linear η rowH;let y:=linear η rowY;let l:=linear η ueg
 have k:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 64 i) j;have rz:residue 64 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,<-mul_add] at q;have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero);apply eq_zero_of_pow_eq_zero (n:=2^6);rw[add_pow_char_pow _ _ 2,mul_pow];exact v
 have up:=congrArg (fun z:F[X]=>z^(2^6)) k
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^6:ℕ)≠0),show (2^6:ℕ)=64 by decide,
     uAHX,uAHX] at up
 let N:=form65 (a^64) (b^64) (c^64) l 1;let T:=form65 (d^64) (f^64) (g^64) l 1
 have ac:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply uAXP o top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^64) (e^64)*h^64+form65 D E G (p^64) (e^64)=0 at j;linear_combination form65 A B C₀ (p^64) (e^64)*up-form65 (a^64) (b^64) (c^64) (p^64) (e^64)*j
 have aa:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at m;apply mul_left_cancel₀ ab;change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_;linear_combination N*m-e*ac
 have nn:a≠0\/b≠0\/(c≠0/\e.natDegree<=21):=by
  rcases hi with u|v|⟨w,sm⟩
  .exact .inl (by intro zz;apply u;simp [ea,zz])
  .exact .inr (.inl (by intro zz;apply v;simp [eb,zz]))
  exact .inr (.inr ⟨by intro zz;apply w;simp[ec,zz],sm⟩)
 have s:IsCoprime e p:=(IsCoprime.pow_iff (by decide:0<(64:ℕ)) (by decide:0<(64:ℕ))).mp o
 apply uAlB (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η s en r dp x
   (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn k
 simpa only[N,T,form65,mul_one,one_pow] using aa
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
private lemma gap67 {h x y:F[X]}(b:h.natDegree=32768)(dy:y.natDegree<=19000)(a:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have d:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
  have c:h*x= -y:=eq_neg_of_add_eq_zero_left a;have dd:=natDegree_mul d nz;rw[c,natDegree_neg] at dd;omega
 exact ⟨zx,by simpa[zx] using a⟩
private lemma pair67 {a b u v:F[X]}(un:u≠0)(c:IsCoprime u v)(d:1345<u.natDegree)(db:b.natDegree<=1345)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=c.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr d) ((natDegree_le_of_dvd f bn).trans db)
 rw[z,zero_mul,add_zero] at e;exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private lemma uAm1 {A B C₀ D E G p e u:F[X]} [PerfectRing F 2](η:BF64 →+* F)(en:e≠0)(q:IsCoprime (e^64) (p^64))(top:3272<max (p^64).natDegree (e^64).natDegree)(j:u=linear η ueg*e^64+p^64)(g:A.natDegree<=1345)(i:B.natDegree<=1345)(r:C₀.natDegree<=1345)(s:D.natDegree<=1345)(t:E.natDegree<=1345)(v:G.natDegree<=1345)(nz:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=21))(x:p.natDegree<=269)(m:e.natDegree<=269)(k:246<=max p.natDegree e.natDegree)(o:C₀≠0)(d:linear η ujv*form65 A B C₀ u (e^64)+form65 D E G u (e^64)=0)(n:p*C₀=e*G):False:=by
 let y:=linear η rowY;let h:=linear η rowH;let l:=linear η ueg;have dy:y.natDegree<=32:=ujC η rowY 5 (by decide)
 have dl:l.natDegree<=32:=ujC η ueg 5 (by decide)
 let V:=A*l^2+B*l+C₀;let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree<=1345) (db:b.natDegree<=1345) (dc:c.natDegree<=1345):
    (a*l^2+b*l+c).natDegree<=1409:=by
  apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  .apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have z:V.natDegree<=1409:=bound A B C₀ g i r;have dw:W.natDegree<=1409:=bound D E G s t v
 have dd:(D+A*y).natDegree<=1409:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree<=1409:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have w:(W+V*y).natDegree<=1441:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have f:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply uAiS η (by exact g.trans (by decide)) (by exact i.trans (by decide))
  z dd de w (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at nz ⊢ <;> tauto) x m k en q top
 .exact f.symm ▸ o
 .rw[high67 η] at d
  change (y+h^64)*form65 A B C₀ u (e^64)+form65 D E G u (e^64)=0 at d;change u=l*e^64+p^64 at j;rw[j] at d;change form65 A B V (p^64) (e^64)*h^64+form65 (D+A*y) (E+B*y) (W+V*y) (p^64) (e^64)=0;unfold form65 at *;rw[CharTwo.add_sq] at d;unfold W V;linear_combination d
 .change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[f];unfold form65 V W;linear_combination (norm:=(ring_nf;simp [CharTwo.two_eq_zero])) n
lemma uAbE [PerfectRing F 2](η:BF64 →+* F) {S:Source F} {p A B C₀ D E G:F[X]}(f:Frame S 64 32768 (linear η ujv) (linear η ueg) p)(lo:15776<=S.U.natDegree)(hi:S.U.natDegree<=17216)(q:A.natDegree<=1345)(j:B.natDegree<=1345)(s:C₀.natDegree<=1345)(k:D.natDegree<=1345)(i:E.natDegree<=1345)(l:G.natDegree<=1345)(b:linear η ujv*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)(d:p*C₀=S.e*G):
 A=0/\B=0/\C₀=0/\D=0/\E=0/\G=0:=by
 let h:=linear η ujv;let u:=S.U;let v:=S.e^S.ℓ;have n:v≠0:=pow_ne_zero _ f.en;have y:v.natDegree=64*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top;have m:h.natDegree=32768:=udv η ujv 15 (by decide) (by decide +kernel)
 change h*form65 A B C₀ u v+form65 D E G u v=0 at b
 by_cases z:C₀=0
 .have zg:G=0:=by rw[z,mul_zero] at d;exact (mul_eq_zero.mp d.symm).resolve_left f.en
  have g:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un);unfold form65 at b;rw[z,zg] at b;linear_combination b
  have cap:(D*u+E*v).natDegree<=19000:=by
   apply (natDegree_add_le _ _).trans;apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap67 m cap g;obtain ⟨za,zb⟩:=pair67 f.un f.redU (by omega) j wa
  obtain ⟨zd,ze⟩:=pair67 f.un f.redU (by omega) i wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have c:A≠0\/B≠0\/(C₀≠0/\S.e.natDegree<=21):=by
  by_cases x:S.e.natDegree<=21
  .exact .inr (.inr ⟨z,x⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! c
  unfold form65 at b;rw[c.1,c.2] at b;have g:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination b
  have cut:1345<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair67 n f.redU.symm.pow_right cut k
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact g)
  obtain ⟨r,_⟩:=pair67 n f.redU.symm cut i w;exact z (gap67 m (l.trans (by decide)) r).1
 exfalso
 have o:IsCoprime (S.e^64) (p^64):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have top:3272<max (p^64).natDegree (S.e^64).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply uAm1 (u:=S.U) η f.en o top (by simpa only[f.len] using f.eu)
  q j s k i l c (by omega) (by omega) (by omega) z _ d
 unfold v at b;rwa[f.len] at b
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
private lemma uAnM (f:Frame S 64 32768 hiK loK p)(s:15776<=S.U.natDegree)(r:S.U.natDegree<=17216)(k:max S.e.natDegree p.natDegree<=269)
 {B:ℕ}(g:269+1345<=B)(no:¬Witness S B)(w:Fin 3->Bool->K[X])(c:∀j i,(w j i).natDegree<=1345)(d:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ;change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at d;rw[Fin.sum_univ_three] at d
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at d
 have h:S.U∣w 2 true+hiK*w 2 false:=by
  apply (f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right;refine ⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩;change _*v^2=_;linear_combination d
 have o:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true;let b:=w 2 false;have l:=c 2 true;have db:=c 2 false;change a.natDegree<=1345 at l;change b.natDegree<=1345 at db;change S.U∣a+hiK*b at h;have d:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have m:S.e*a-p*b=0:=by
   by_contra ne
   apply no;apply f.witness;refine ⟨1,by decide,_,ne,?_,?_⟩
   .rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans k) l).trans g))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans k) db).trans g))))
   intro R _ _ σ x y nil hJ hU _;rw[pow_one] at nil;rw[nil,add_zero,d];obtain ⟨z,hz⟩:=h;rw[hz];change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_;rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,hJ,hU,zero_mul,zero_mul,mul_zero,sub_zero]
  exact (sub_eq_zero.mp m).symm
 have q:hiK*form65 (w 0 false) (w 1 false) (w 2 false) S.U v+
   form65 (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold form65;linear_combination d
 obtain ⟨z0,z1,z2,z3,z4,z5⟩:=uAbE ηK f s r (c 0 false) (c 1 false) (c 2 false)
   (c 0 true) (c 1 true) (c 2 true) q o
 intro j i
 fin_cases j <;> cases i
 .exact z0
 .exact z3
 .exact z1
 .exact z4
 .exact z2
 .exact z5
lemma Frame.uATS (f:Frame S 64 32768 hiK loK p)(lo:15776<=S.U.natDegree)(hi:S.U.natDegree<=17216)(k n c r B:ℕ)(ek:k<=1345)(aa:n=2)(ec:c<=269)(a:max S.e.natDegree p.natDegree<=c)(b:269+1345<=B)(l:0<r)(ab:r<=64)(high:32768+k+n*S.U.natDegree<(B+1)*r)(d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=32768:=udv ηK ujv 15 (by decide) (by decide +kernel)
 by_contra no
 have q:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans a),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have s:Packed S 1 0 c hiK:=by
  refine ⟨here S.e*C hiK-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ a
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have dv:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact q;exact s
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=32768+k+n*S.U.natDegree:=by
  have m:(pick (1:K[X]) hiK z.2.1).natDegree<=32768:=by unfold pick;split;simp;exact hd.le
  have o:(H z.2).natDegree<=32768+k:=natDegree_mul_le.trans
    (Nat.add_le_add m (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add o ((Nat.add_le_add (Nat.mul_le_mul_left _ dv) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have h (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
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
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[eq] at u0
  subst n
  have z:=uAnM f lo hi (a.trans ec) b no w
   (fun _ _=>(row_deg _).trans ek) u0
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top h (by rwa[f.len]) nc
 exact no (f.witness ⟨r,l,g,gn,dg.trans_lt high,hg⟩)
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
lemma Frame.u0e (f:Frame S P D h l p)(s:h.natDegree=D)(c k n r B:ℕ)(o:max S.e.natDegree p.natDegree<=c)(aa:k<S.U.natDegree)(ac:k+n*S.U.natDegree<D)(ae:0<r)(af:r<=P)(high:D+k+n*S.U.natDegree<(B+1)*r)(w:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have e0:Packed S 1 0 c (1:K[X]):=by
  refine ⟨here S.e,(here_deg S.e).trans ((le_max_left _ _).trans o),?_⟩
  intro R _ _ σ x y nil hJ hU he
  rw[map_one,see_here,pow_one,pow_zero,mul_one,one_mul]
 have e1:Packed S 1 0 c h:=by
  refine ⟨here S.e*C h-here p,?_,?_⟩
  .apply (natDegree_sub_le _ _).trans
   apply le_trans _ o
   apply max_le_max _ (here_deg p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (here_deg S.e) (natDegree_C h).le)
  intro R _ _ σ x y nil hJ hU he
  rw[f.ej,eval₂_add,eval₂_mul] at hJ
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,see_here,see_eval]
  change S.e.eval₂ σ x*(h.eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination hJ
 obtain ⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have q:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool × Fin (k+1)
 let H (i:I):K[X]:=pick 1 h i.1 * Polynomial.X^i.2.val
 let R (z:Fin (n+1) × I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1) × I):Packed S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:Packed S 1 0 c (pick 1 h z.2.1):=by unfold pick;split;exact e0;exact e1
  have p1:Packed S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1) × I):(R z).natDegree<=D+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) h z.2.1).natDegree<=D:=by unfold pick;split;simp;exact s.le
  have d1:(H z.2).natDegree<=D+k:=natDegree_mul_le.trans
    (Nat.add_le_add d0 (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add d1 ((Nat.add_le_add (Nat.mul_le_mul_left _ q) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have ad (u:Fin (n+1) × I->K) (ne:u≠0) :(∑ z,C (u z)*R z)≠0:=by
  let b (i:Bool) (j:Fin (n+1)):=row (fun z:Fin (k+1)=>u (j,i,z))
  let a (i:Bool):=∑j:Fin (n+1),b i j*v^j.val*S.U^(n-j.val)
  have db (i:Bool):(a i).natDegree<D:=by
   apply lt_of_le_of_lt _ ac
   apply natDegree_sum_le_of_forall_le
   intro j _
   apply natDegree_mul_le.trans
   apply (Nat.add_le_add natDegree_mul_le le_rfl).trans
   rw[add_assoc,natDegree_pow,show (S.U^(n-j.val)).natDegree=(n-j.val)*S.U.natDegree by rw[natDegree_pow]]
   refine Nat.add_le_add (row_deg _) ((Nat.add_le_add (Nat.mul_le_mul_left _ q) le_rfl).trans ?_)
   rw[<-add_mul,Nat.add_sub_of_le (show j.val<=n by omega)]
  have m (i:Bool) (zero:a i=0):∀j,b i j=0:=by
   refine uk4.layers f.un f.redU n (b i) ?_ zero
   intro j div
   by_contra nz
   exact (not_le.mpr aa) ((natDegree_le_of_dvd div nz).trans (row_deg _))
  intro zero
  have d:a true+h*a false=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   unfold a
   rw[Finset.mul_sum,<-Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro j _
   have ab:(∑i:I,C (u (j,i))*H i)=b true j+h*b false j:=by
    change (∑i:Bool × Fin (k+1),C (u (j,i))*H i)=_
    rw[Fintype.sum_prod_type,Fintype.sum_bool]
    simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,b,row,Finset.mul_sum]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
   rw[<-mul_assoc h (b false j*v^j.val),<-mul_assoc h (b false j),
    <-add_mul,<-add_mul,<-ab,Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  have z:a false=0:=by
   by_contra nz
   have hn:h≠0:=by intro zero;rw[zero,natDegree_zero] at s;omega
   have deg:=natDegree_mul hn nz
   rw[eq_neg_of_add_eq_zero_right d,natDegree_neg] at deg
   have:=db true
   omega
  rw[z,mul_zero,add_zero] at d
  apply ne
  funext ⟨j,i,t⟩
  cases i
  .exact row_zero _ (m false z j) t
  exact row_zero _ (m true d j) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1) × I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using w
 obtain ⟨g,gn,dg,hg⟩:=interpolateWith S R 1 (n*S.ℓ) (c+k) r _ pk top ad (by rwa[f.len]) nc
 exact f.witness ⟨r,ae,g,gn,dg.trans_lt high,hg⟩
lemma Frame.uD0H (f:Frame S 64 32768 h l p)(b:h.natDegree=32768)(d:S.U.Separable)(q:17248<=S.U.natDegree)(o:S.U.natDegree<=31000):
  ∃ M:ℕ,Witness S M /\ 576*M<=2097152+265*S.U.natDegree:=by
 have top:S.U.natDegree=max (64*S.e.natDegree+32) (64*p.natDegree):=f.top;let c:=S.U.natDegree/64;have a:max S.e.natDegree p.natDegree<=c:=by unfold c;omega
 have n:269<=c /\ 64*c<=S.U.natDegree /\ S.U.natDegree<64*c+64:=by unfold c;omega
 let M:=(32768+S.U.natDegree+3*c)/3
 have m:=f.witness (f.u8T b 1 c (3*c) 3 M a (by omega) (by omega)
    (by decide) (by decide) (by unfold M;omega) (by omega))
 let k:=49*c/43;let N:=(32768+k+45*S.U.natDegree)/49
 have g:=f.ujm d b m c k 45 49 N a
   (by unfold M k;omega) (by unfold N k;omega) (by decide) (by decide)
   (by unfold N;omega) (by unfold k;omega)
 let R:=(32768+2*c+30*S.U.natDegree)/40
 have i:=f.ujm d b g c (2*c) 30 40 R a
   (by unfold N k;omega) (by unfold R;omega) (by decide) (by decide)
   (by unfold R;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have j:=f.ujm d b i c (9*c) 4 9 T a
   (by unfold R;omega) (by unfold T;omega) (by decide) (by decide)
   (by unfold T;omega) (by omega)
 exact ⟨T,j,by unfold T;omega⟩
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
lemma uCRL (A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(J e:K[X])(o:J≠0)(m:e≠0)(n:A.secondG B=J^(2^4))(l:B.den=e^(2^4))(num:2^4*J.natDegree=524288+B.den.natDegree)(b:Finset L):
  let U:=alphaY (C A.eta) B.num B.den
  31000<=(U.natDegree:ℤ) \/
    320*Mass (A.secondG B) U b<=2097152+133*(U.natDegree:ℤ) /\
     ((U.natDegree:ℤ)<=12032 \/
       576*Mass (A.secondG B) U b<=2097152+265*(U.natDegree:ℤ)):=by
 intro U
 obtain ⟨S,a,f,dy,sep,dz,bound⟩:=urb A B 4 J e o m n l num b ueg ujv 32768
  (by decide) (udv emb ueg 5 (by decide) (by decide +kernel)) uAPo
 change S.U.natDegree=U.natDegree at dy;change ∀ M:ℕ,Witness S M->Mass (A.secondG B) U b<=(M:ℤ) at bound;have t:S.U.natDegree=max (64*S.e.natDegree+32) (64*a.natDegree):=f.top
 by_cases r:31000<=S.U.natDegree
 .left;omega
 right
 have d:(linear emb ujv).natDegree=32768:=udv emb ujv 15 (by decide) (by decide +kernel)
 by_cases j:17248<=S.U.natDegree
 .obtain ⟨M,hM,price⟩:=f.uD0H d sep j (by omega)
  have:=bound M hM;omega
 let c:=S.U.natDegree/64;let M:=(32768+5*c+2*S.U.natDegree)/5
 have g:Witness S M:=by
  by_cases k:15776<=S.U.natDegree
  .exact f.uATS k (by omega) (5*c) 2 c 5 M
    (by unfold c;omega) rfl (by unfold c;omega) (by unfold c;omega)
    (by unfold M;omega) (by decide) (by decide) (by unfold M;omega) (by omega)
  exact f.u0e d c (5*c) 2 5 M
   (by unfold c;omega) (by unfold c;omega) (by unfold c;omega)
   (by decide) (by decide) (by unfold M;omega) (by omega)
 have pay:=bound _ g
 by_cases done:S.U.natDegree<=12032
 .unfold M c at pay;omega
 let B:=(32768+2*c+30*S.U.natDegree)/40
 have h:=f.ujm sep d g c (2*c) 30 40 B
   (by unfold c;omega) (by unfold M c;omega) (by unfold B c;omega)
   (by decide) (by decide) (by unfold B;omega) (by omega)
 let T:=(32768+9*c+4*S.U.natDegree)/9
 have next:=f.ujm sep d h c (9*c) 4 9 T
   (by unfold c;omega) (by unfold B c;omega) (by unfold T c;omega)
   (by decide) (by decide) (by unfold T;omega) (by omega)
 have i:=bound T next;unfold T c at i;unfold M c at pay;omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitJointMain67
