import ProximityPrize.SubmissionBinaryLower.JEnd65
import ProximityPrize.SubmissionBinaryLower.JQuart65
set_option Elab.async false
set_option linter.all false
section UnitJConic65
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
open uoI
private lemma filterMul (i:ℕ)(p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n;rw[coeff_residue,coeff_mul,coeff_mul];split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
  by_cases z:(q^128).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero;rintro ⟨u,v⟩ mem;have a:u+v=n:=Finset.mem_antidiagonal.mp mem;dsimp only
 by_cases z:(q^128).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z;norm_num at hk;rw[coeff_residue,ite_eq_right (show u%128≠i by omega),zero_mul]
private lemma rootAux [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq =>
  obtain ⟨a,ea⟩:=hp;obtain ⟨b,eb⟩:=hq;exact ⟨a+b,by rw[residue_add,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c =>
  by_cases e:n%128=i
  .have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[coeff_residue,e]
    simp[coeff_residue,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c;have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7;refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩;rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[coeff_residue,e]
  simp[coeff_residue,coeff_monomial,k]
private lemma root [PerfectRing F 2](i:ℕ)(p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=rootAux i p;refine ⟨q,e,?_⟩
 by_cases a:q=0
 .simp[a]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr;intro j hj;simp[coeff_residue,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ a),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private lemma project {A B C₀ a b c:F[X]} {i:ℕ}(p e:F[X])(d:residue 128 i A=Polynomial.X^i*a^128)(f:residue 128 i B=Polynomial.X^i*b^128)(g:residue 128 i C₀=Polynomial.X^i*c^128):
 residue 128 i (form65 A B C₀ (p^128) (e^128))=Polynomial.X^i*(form65 a b c p e)^128:=by
 unfold form65
 rw[residue_add,residue_add,<-pow_mul,<-pow_mul,show (128*2:ℕ)=2*128 by decide,
   pow_mul,pow_mul,filterMul,filterMul,filterMul,filterMul,d,f,g]
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma uBCt (a b c p e:F[X]):
 (form65 a b c p e)^128=form65 (a^128) (b^128) (c^128) (p^128) (e^128):=by
 unfold form65;rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private lemma push65 {a b c d f g h p e N T:F[X]}(j:e≠0)(q:form65 a b c p e*h+form65 d f g p e=0)(i:p*N=e*T):
 (a*h+d)*T^2+(b*h+f)*T*N+(c*h+g)*N^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 j);unfold form65 at q;linear_combination N^2*q-((a*h+d)*(p*N+e*T)+(b*h+f)*e*N)*i
private lemma uvW {A B:F[X]}(b:A≠0\/B≠0):
 ∃ i:ℕ,residue 128 i A≠0\/residue 128 i B≠0:=by
 have a (x:F[X]) (nx:x≠0):residue 128 (x.natDegree%128) x≠0:=by
  intro z;have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[coeff_residue,ite_true,coeff_zero] at w;exact leadingCoeff_ne_zero.mpr nx w
 rcases b with h|h
 .exact ⟨_,Or.inl (a _ h)⟩
 exact ⟨_,Or.inr (a _ h)⟩
lemma uCXW [PerfectRing F 2](η:BF64 →+* F)
 {A B C₀ D E G p e:F[X]}(dA:A.natDegree<=453)(dB:B.natDegree<=453)(dC:C₀.natDegree<=453)(dD:D.natDegree<=453)(dE:E.natDegree<=453)(dG:G.natDegree<=517)(nz:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=4))(dp:p.natDegree<=65)(r:e≠0)(cp:IsCoprime (e^128) (p^128))(top:1200<max (p^128).natDegree (e^128).natDegree)(s:form65 A B C₀ (linear η low5) 1≠0)(j:form65 A B C₀ (p^128) (e^128)*(linear η top52)^128+form65 D E G (p^128) (e^128)=0)(m:p*form65 A B C₀ (linear η low5) 1=
  e*((linear η base52)*form65 A B C₀ (linear η low5) 1+form65 D E G (linear η low5) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 128 i A≠0 \/ residue 128 i B≠0 \/ (residue 128 i C₀≠0/\e.natDegree<=4):=by
  rcases nz with a|b|⟨c,de⟩
  .obtain ⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact ⟨i,by tauto⟩
  .obtain ⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact ⟨i,by tauto⟩
  obtain ⟨i,h⟩:=uvW (A:=C₀) (B:=C₀) (.inl c);exact ⟨i,by tauto⟩
 obtain ⟨a,ea,da⟩:=root i A;obtain ⟨b,eb,db⟩:=root i B;obtain ⟨c,ec,dc⟩:=root i C₀;obtain ⟨d,ed,dd⟩:=root i D;obtain ⟨f,ef,df⟩:=root i E;obtain ⟨g,eg,dg⟩:=root i G;let h:=linear η top52;let y:=linear η base52;let l:=linear η low5
 have low:form65 a b c p e*h+form65 d f g p e=0:=by
  have q:=congrArg (residue 128 i) j;have rz:residue 128 i (0:F[X])=0:=by ext;simp[coeff_residue]
  rw[residue_add,filterMul,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,<-mul_add] at q;have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero);apply eq_zero_of_pow_eq_zero (n:=2^7);rw[add_pow_char_pow _ _ 2,mul_pow];exact v
 have up:=congrArg (fun z:F[X]=>z^(2^7)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^7:ℕ)≠0),show (2^7:ℕ)=128 by decide,
     uBCt,uBCt] at up
 let N:=form65 (a^128) (b^128) (c^128) l 1;let T:=form65 (d^128) (f^128) (g^128) l 1
 have t:form65 A B C₀ l 1*T=form65 D E G l 1*N:=by
  apply uDc9 cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change form65 A B C₀ (p^128) (e^128)*h^128+form65 D E G (p^128) (e^128)=0 at j;linear_combination form65 A B C₀ (p^128) (e^128)*up-form65 (a^128) (b^128) (c^128) (p^128) (e^128)*j
 have k:p*N=e*(y*N+T):=by
  change p*form65 A B C₀ l 1=e*(y*form65 A B C₀ l 1+form65 D E G l 1) at m;apply mul_left_cancel₀ s;change form65 A B C₀ l 1*_=form65 A B C₀ l 1*_;linear_combination N*m-e*t
 have nn:a≠0\/b≠0:=by
  by_contra! z
  have w:residue 128 i C₀≠0/\e.natDegree<=4:=by simpa [ea,eb,z.1,z.2] using hi
  have x:c≠0:=by intro zz;apply w.1;simp [ec,zz]
  apply end65 η x r dp w.2
  .simpa only[N,T,y,l,form65,z.1,z.2,zero_pow (by decide:(128:ℕ)≠0),zero_mul,
    zero_add,one_pow,mul_one] using k
  simpa only[form65,h,z.1,z.2,zero_mul,zero_add] using low
 apply uDHC (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn
 have o:=push65 r low k;simp only[N,T,form65,mul_one,one_pow] at o;exact o
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.J65
open Polynomial ucw ukN
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma gap65 {h x y:F[X]}(b:h.natDegree=16384)(dy:y.natDegree<=9000)(a:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have d:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
  have c:h*x= -y:=eq_neg_of_add_eq_zero_left a;have dd:=natDegree_mul d nz;rw[c,natDegree_neg] at dd;omega
 exact ⟨zx,by simpa[zx] using a⟩
private lemma pair65 {a b u v:F[X]}(un:u≠0)(c:IsCoprime u v)(d:325<u.natDegree)(db:b.natDegree<=325)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=c.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr d) ((natDegree_le_of_dvd f bn).trans db)
 rw[z,zero_mul,add_zero] at e;exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private lemma uDja {A B C₀ D E G p e u:F[X]} [PerfectRing F 2](η:BF64 →+* F)(x:e≠0)(n:IsCoprime (e^128) (p^128))(top:1200<max (p^128).natDegree (e^128).natDegree)(j:u=linear η low5*e^128+p^128)(g:A.natDegree<=325)(i:B.natDegree<=325)(o:C₀.natDegree<=325)(q:D.natDegree<=325)(r:E.natDegree<=325)(s:G.natDegree<=325)(z:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=4))(v:p.natDegree<=65)(m:C₀≠0)(d:linear η high5*form65 A B C₀ u (e^128)+form65 D E G u (e^128)=0)(k:p*C₀=e*G):False:=by
 let y:=linear η base52;let h:=linear η top52;let l:=linear η low5;have dy:y.natDegree<=64:=ujC η base52 6 (by decide)
 have dl:l.natDegree<=64:=ujC η low5 6 (by decide)
 let V:=A*l^2+B*l+C₀;let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree<=325) (db:b.natDegree<=325) (dc:c.natDegree<=325):
    (a*l^2+b*l+c).natDegree<=453:=by
  apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  .apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have w:V.natDegree<=453:=bound A B C₀ g i o;have dw:W.natDegree<=453:=bound D E G q r s
 have dd:(D+A*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have t:(W+V*y).natDegree<=517:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have f:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply uCXW η (by exact g.trans (by decide)) (by exact i.trans (by decide))
  w dd de t (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at z ⊢ <;> tauto) v x n top
 .exact f.symm ▸ m
 .rw[ukN.split η] at d
  change (y+h^128)*form65 A B C₀ u (e^128)+form65 D E G u (e^128)=0 at d;change u=l*e^128+p^128 at j;rw[j] at d;change form65 A B V (p^128) (e^128)*h^128+form65 (D+A*y) (E+B*y) (W+V*y) (p^128) (e^128)=0;unfold form65 at *;rw[CharTwo.add_sq] at d;unfold W V;linear_combination d
 .change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[f];unfold form65 V W;linear_combination (norm:=(ring_nf;simp [CharTwo.two_eq_zero])) k
private lemma gap66 {h x y:F[X]}(b:h.natDegree=16384)(dy:y.natDegree<=16383)(a:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have d:h≠0:=by intro z;rw[z,natDegree_zero] at b;omega
  have c:h*x= -y:=eq_neg_of_add_eq_zero_left a;have dd:=natDegree_mul d nz;rw[c,natDegree_neg] at dd;omega
 exact ⟨zx,by simpa[zx] using a⟩
private lemma u1A {a b c u v:F[X]}(un:u≠0)(f:IsCoprime u v)(h:325<u.natDegree)(db:b.natDegree<=325)(j:c.natDegree<=325)(d:form65 a b c u v=0):a=0/\b=0/\c=0:=by
 unfold form65 at d
 have i:u∣c:=(f.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination d⟩
 have g:c=0:=by
  by_contra nz
  exact (not_le.mpr h) ((natDegree_le_of_dvd i nz).trans j)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un;rw[g] at d;linear_combination d
 obtain ⟨aa,bb⟩:=pair65 un f h db e;exact ⟨aa,bb,g⟩
lemma uBgt [PerfectRing F 2](η:BF64 →+* F) {S:Source F} {p A B C₀ D E G:F[X]}(f:Frame S 128 16384 (linear η high5) (linear η low5) p)(y:5568<=S.U.natDegree)(hi:S.U.natDegree<=8384)(s:A.natDegree<=325)(j:B.natDegree<=325)(m:C₀.natDegree<=325)(n:D.natDegree<=325)(c:E.natDegree<=325)(k:G.natDegree<=325)(b:linear η high5*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)(g:p*C₀=S.e*G):
 A=0/\B=0/\C₀=0/\D=0/\E=0/\G=0:=by
 let h:=linear η high5;let u:=S.U;let v:=S.e^S.ℓ;have o:v≠0:=pow_ne_zero _ f.en;have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top;have l:h.natDegree=16384:=udv η high5 14 uhw.1 uhw.2;change h*form65 A B C₀ u v+form65 D E G u v=0 at b
 by_cases lo:7488<=S.U.natDegree
 case neg =>
  have cap:(form65 D E G u v).natDegree<=16383:=by
   have su:u.natDegree<7488:=by unfold u;omega
   have sv:v.natDegree<7488:=by omega
   unfold form65;apply (natDegree_add_le _ _).trans;refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
   .apply natDegree_mul_le.trans
    have h:(E*u).natDegree<=E.natDegree+u.natDegree:=natDegree_mul_le;omega
   .apply natDegree_mul_le.trans
    rw[natDegree_pow];omega
  obtain ⟨ab,de⟩:=gap66 l cap b;obtain ⟨aa,bb,cc⟩:=u1A f.un f.redU (by omega) j m ab
  obtain ⟨dd,ee,gg⟩:=u1A f.un f.redU (by omega) c k de
  exact ⟨aa,bb,cc,dd,ee,gg⟩
 by_cases z:C₀=0
 .have zg:G=0:=by rw[z,mul_zero] at g;exact (mul_eq_zero.mp g.symm).resolve_left f.en
  have i:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un);unfold form65 at b;rw[z,zg] at b;linear_combination b
  have cap:(D*u+E*v).natDegree<=9000:=by
   apply (natDegree_add_le _ _).trans;apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap65 l cap i;obtain ⟨za,zb⟩:=pair65 f.un f.redU (by omega) j wa
  obtain ⟨zd,ze⟩:=pair65 f.un f.redU (by omega) c wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have d:A≠0\/B≠0\/(C₀≠0/\S.e.natDegree<=4):=by
  by_cases x:S.e.natDegree<=4
  .exact .inr (.inr ⟨z,x⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! d
  unfold form65 at b;rw[d.1,d.2] at b;have i:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination b
  have cut:325<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair65 o f.redU.symm.pow_right cut n
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact i)
  obtain ⟨r,_⟩:=pair65 o f.redU.symm cut c w;exact z (gap65 l (k.trans (by decide)) r).1
 exfalso
 have q:IsCoprime (S.e^128) (p^128):=by
  have a:=f.redU.symm;rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a;exact a
 have top:1200<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply uDja (u:=S.U) η f.en q top (by simpa only[f.len] using f.eu)
  s j m n c k d (by omega) z _ g
 unfold v at b;rwa[f.len] at b
end
end ProximityPrize.SubmissionBinaryLower.ucG.J65
end UnitJConic65
section UnitTower67
section EarlierProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open ucw Polynomial ukN
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def rowU:List BF64:=[elt 0x121761afcd1e7446,elt 0x4ee354161678a4f2,elt 0xcd4fbc9f1bcf7807,elt 0x3693c979cb4f5e71,elt 0xc81bcd8547a4f32a,elt 0xf6930360043a3c2b]
def rowV:List BF64:=[elt 0xd410e506ee6b42f4,elt 0xe66b46bdbe4ee744,elt 0x1a96a7b000e669e9,elt 0xa6c24e91b9e37ee5,elt 0x641eb5a1dc4f12d3]
def rowZ:List BF64:=[elt 0xc678ffadaba6fecd,elt 0x4c387c4807573991,elt 0xbd214dc87979673d,elt 0xcfc6c8982b10dce1]
private lemma lowSplit : ucw.sq low5=plus (plus rowU (ucw.scale (elt 0x6dcdd9a3750742f9) low5)) (ucw.shift 7 [elt 0xffcf359ea65baeb3]):=by decide +kernel
private lemma midSplit : ucw.sq rowU=plus (plus rowV (ucw.scale (elt 0x1341ff9970da57a0) low5)) (ucw.scale (elt 0xbee1b3f3b50da2d5) rowU):=by decide +kernel
private lemma topSplit : base52=plus (plus (plus (ucw.scale (elt 0xae6eac101943065d) low5) (ucw.scale (elt 0xa3e9a63101f270c4) rowU)) (ucw.scale (elt 0x96ef668fb658f431) rowV)) rowZ:=by decide +kernel
structure Basis (l y:F[X]) where
 u:F[X]
 v:F[X]
 z:F[X]
 q:F[X]
 a:F
 b:F
 c:F
 d:F
 e:F
 g:F
 dl : l.natDegree=64
 du : u.natDegree=32
 dv : v.natDegree=16
 dz : z.natDegree=8
 low : l^2=u+C a*l+q^128
 mid : u^2=v+C b*l+C c*u
 top : y=C d*l+C e*u+C g*v+z
def basis (η:BF64 →+* F):Basis (linear η low5) (linear η base52) where
 u:=linear η rowU
 v:=linear η rowV
 z:=linear η rowZ
 q:=linear η [elt 0xffcf359ea65baeb3]
 a:=η (elt 0x6dcdd9a3750742f9)
 b:=η (elt 0x1341ff9970da57a0)
 c:=η (elt 0xbee1b3f3b50da2d5)
 d:=η (elt 0xae6eac101943065d)
 e:=η (elt 0xa3e9a63101f270c4)
 g:=η (elt 0x96ef668fb658f431)
 dl:=udv η low5 6 unQ.1 unQ.2
 du:=udv η rowU 5 (by decide) (by decide +kernel)
 dv:=udv η rowV 4 (by decide) (by decide +kernel)
 dz:=udv η rowZ 3 (by decide) (by decide +kernel)
 low:=by
  unfold linear;rw[<-lsq,lowSplit,lplus,lplus,lscale,lshift]
  rfl
 mid:=by
  unfold linear;rw[<-lsq,midSplit,lplus,lplus,lscale,lscale]
  rfl
 top:=by
  unfold linear
  conv=>lhs;rw[topSplit,lplus,lplus,lplus,lscale,lscale,lscale]
  rfl
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end EarlierProof
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucG.R67
open Polynomial
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
def Flat (a:F[X]):Prop:=∃p:F[X],a=p^128
def Layer (P:F[X]->Prop)(u b:F[X]):Prop:=∃p q:F[X],P p /\ P q /\ b=p+q*u
structure Closed (P:F[X]->Prop):Prop where
 zero:P 0
 add:∀{a b},P a->P b->P (a+b)
 sc:∀{a b},P a->Flat b->P (a*b)
lemma flatClosed:Closed (Flat (F:=F)):=by
 constructor
 .exact ⟨0,by simp⟩
 .rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b,(add_pow_char_pow a b 2 7).symm⟩
 rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩;exact ⟨a*b,(mul_pow _ _ _).symm⟩
namespace Closed
variable {P:F[X]->Prop}(h:Closed P) {x u:F[X]}
include h
lemma lift (a:P x)(u:F[X]):Layer P u x:=⟨x,0,a,h.zero,by ring⟩
lemma times (a:P x)(u:F[X]):Layer P u (x*u):=⟨0,x,h.zero,a,by ring⟩
lemma layer (u:F[X]):Closed (Layer P u):=by
 constructor
 .exact h.lift h.zero u
 .rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
  exact ⟨a+c,b+d,h.add ha hc,h.add hb hd,by ring⟩
 rintro _ t ⟨a,b,ha,hb,rfl⟩ ht;exact ⟨a*t,b*t,h.sc ha ht,h.sc hb ht,by ring⟩
lemma scale [PerfectRing F 2](d:P x)(a:F):P (C a*x):=by
 rw[mul_comm];apply h.sc d;let b:=((frobeniusEquiv F 2).symm^[7]) a;have c:b^128=a:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 a 7;exact ⟨C b,by rw[<-map_pow,c]⟩
end Closed
def Spaced (P:F[X]->Prop)(d:ℕ):Prop:=∀{p},P p -> d∣p.natDegree
lemma flatSpaced:Spaced (Flat (F:=F)) 128:=by
 rintro _ ⟨p,rfl⟩;rw[natDegree_pow];exact dvd_mul_right _ _
lemma Spaced.down {P:F[X]->Prop} {d:ℕ}(i:0<d)(h:Spaced P (2*d))(u:F[X])(f:u.natDegree=d):Spaced (Layer P u) d:=by
 rintro _ ⟨a,b,ha,hb,rfl⟩;obtain ⟨x,hx⟩:=h ha;obtain ⟨y,hy⟩:=h hb
 by_cases z:b=0
 .rw[z,zero_mul,add_zero,hx]
  exact ⟨2*x,by ring⟩
 have nu:u≠0:=by intro g;rw[g,natDegree_zero] at f;omega
 have db:(b*u).natDegree=d*(2*y+1):=by rw[natDegree_mul z nu,f,hy];ring
 have c:a.natDegree=d*(2*x):=by rw[hx];ring
 have j:a.natDegree≠(b*u).natDegree:=by
  rw[c,db];exact fun e=>by have:=Nat.eq_of_mul_eq_mul_left i e;omega
 rcases lt_or_gt_of_ne j with lt|gt
 .rw[natDegree_add_eq_right_of_natDegree_lt lt,db];exact dvd_mul_right _ _
 rw[natDegree_add_eq_left_of_natDegree_lt gt,c];exact dvd_mul_right _ _
variable {l y:F[X]}(s:Basis l y)
abbrev L1 (l:F[X]):F[X]->Prop:=Layer Flat l
abbrev L2 {l y:F[X]}(s:Basis l y):F[X]->Prop:=Layer (L1 l) s.u
abbrev L3 {l y:F[X]}(s:Basis l y):F[X]->Prop:=Layer (L2 s) s.v
lemma close1 (l:F[X]):Closed (L1 l):=flatClosed.layer l
lemma close2:Closed (L2 s):=(close1 l).layer s.u
lemma close3:Closed (L3 s):=(close2 s).layer s.v
lemma uAmG:Spaced (L2 s) 32:=
 Spaced.down (d:=32) (by decide) (Spaced.down (d:=64) (by decide) flatSpaced l s.dl) s.u s.du
lemma uAXO:Spaced (L3 s) 16:=Spaced.down (d:=16) (by decide) (uAmG s) s.v s.dv
variable [PerfectRing F 2]
lemma firstSquare {a:F[X]}(e:L1 l a):L2 s (a*l^2):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=e;have T:L1 l (c+d*l):=⟨_,_,hc,hd,rfl⟩;have b:=close1 l;have h2:=close2 s
 have L:L2 s ((c+d*l)*l):=by
  have m:=b.add (flatClosed.times hc l)
    (b.add (b.scale (flatClosed.times hd l) s.a)
      (flatClosed.lift (flatClosed.sc hd (show Flat (s.q^128) from ⟨_,rfl⟩)) l))
  convert h2.add (b.lift m s.u) (b.times (flatClosed.lift hd l) s.u) using 1
  linear_combination d*s.low
 rw[s.low,mul_add,mul_add,mul_left_comm (c+d*l) (C s.a)]
 exact h2.add (h2.add (b.times T s.u) (h2.scale L s.a))
  (b.lift (b.sc T (show Flat (s.q^128) from ⟨_,rfl⟩)) s.u)
lemma firstL {a:F[X]}(b:L1 l a):L2 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=b;rw[add_mul,mul_assoc,<-sq]
 exact (close2 s).add ((close1 l).lift (flatClosed.times hc l) s.u)
   (firstSquare s (flatClosed.lift hd l))
lemma secondU {a:F[X]}(e:L2 s a):L3 s (a*s.u):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=e;have h1:=close1 l;have h2:=close2 s;have h3:=close3 s;rw[add_mul,mul_assoc,<-sq,s.mid,mul_add,mul_add,mul_left_comm d (C s.b),mul_left_comm d (C s.c)]
 exact h3.add (h2.lift (h1.times hc s.u) s.v)
  (h3.add (h3.add (h2.times (h1.lift hd s.u) s.v)
   (h2.lift (h2.scale (firstL s hd) s.b) s.v))
    (h2.lift (h2.scale (h1.times hd s.u) s.c) s.v))
lemma secondL {a:F[X]}(b:L2 s a):L3 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=b;rw[add_mul,mul_right_comm d s.u l];exact (close3 s).add ((close2 s).lift (firstL s hc) s.v) (secondU s (firstL s hd))
def cube (a b c d x w:F[X]):F[X]:=a*x^3+b*x^2*w+c*x*w^2+d*w^3
lemma cubeLayer {a b c d:F[X]}(e:Flat a)(f:Flat b)(g:Flat c)(h:Flat d):
 L2 s (cube a b c d l 1):=by
 have m:L1 l (b+a*l):=⟨_,_,f,e,rfl⟩;have n:L1 l (d+c*l):=⟨_,_,h,g,rfl⟩
 convert (close2 s).add (firstSquare s m) ((close1 l).lift n s.u) using 1
 unfold cube;ring
lemma shiftLayer {n t:F[X]}(a:L2 s n)(c:L2 s t):
 ∃b:F[X],L3 s b /\ y*n+t=s.z*n+b:=by
 have h:=close3 s
 refine ⟨_,h.add (h.add (h.add (h.scale (secondL s a) s.d)
  (h.scale (secondU s a) s.e)) (h.scale ((close2 s).times a s.v) s.g))
  ((close2 s).lift c s.v),?_⟩
 linear_combination n*s.top
lemma jump {n t p e:F[X]}(f:L2 s n)(k:L2 s t)(g:n≠0)(d:e≠0)(a:p*n=e*(y*n+t)):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i /\ 0 < i:=by
 obtain ⟨b,hb,ee⟩:=shiftLayer s f k;have o:s.z≠0:=by intro q;have:=s.dz;rw[q,natDegree_zero] at this;omega
 have dz:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul o g,s.dz]
 have r:32∣n.natDegree:=uAmG s f;have db:16∣b.natDegree:=uAXO s hb;have l:(s.z*n).natDegree≠b.natDegree:=by omega
 have j:8∣(s.z*n+b).natDegree /\ 8+n.natDegree<=(s.z*n+b).natDegree:=by
  rcases lt_or_gt_of_ne l with lt|gt
  .rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have c:s.z*n+b≠0:=by intro q;rw[q,natDegree_zero] at j;omega
 rw[ee] at a;have m:p≠0:=left_ne_zero_of_mul (a.symm ▸ mul_ne_zero d c);have h:=congrArg Polynomial.natDegree a;rw[natDegree_mul m g,natDegree_mul d c] at h;exact ⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end UnitTower67
