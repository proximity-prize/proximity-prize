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
private theorem BQi (i:ℕ) (p q:F[X]):
  residue 128 i (p*q^128)=residue 128 i p*q^128:=by
 ext n
 rw[AVl,coeff_mul,coeff_mul]
 split_ifs with h
 .apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ mem
  have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
  dsimp only
  by_cases z:(q^128).coeff v=0
  .rw[z,mul_zero,mul_zero]
  obtain ⟨k,hk,_⟩:=uiL q 7 v z
  norm_num at hk
  rw[AVl,ite_eq_left (show u%128=i by omega)]
 symm
 apply Finset.sum_eq_zero
 rintro ⟨u,v⟩ mem
 have eq:u+v=n:=Finset.mem_antidiagonal.mp mem
 dsimp only
 by_cases z:(q^128).coeff v=0
 .rw[z,mul_zero]
 obtain ⟨k,hk,_⟩:=uiL q 7 v z
 norm_num at hk
 rw[AVl,ite_eq_right (show u%128≠i by omega),zero_mul]
private theorem Cxq [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128:=by
 induction p using Polynomial.induction_on' with
 | add p q hp hq=>
  obtain ⟨a,ea⟩:=hp
  obtain ⟨b,eb⟩:=hq
  exact ⟨a+b,by rw[BGy,ea,eb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_add]⟩
 | monomial n c=>
  by_cases eq:n%128=i
  .have h:residue 128 i (monomial n c)=monomial n c:=by
    ext j
    by_cases k:n=j
    .subst j;simp[AVl,eq]
    simp[AVl,coeff_monomial,k]
   let z:=((frobeniusEquiv F 2).symm^[7]) c
   have d:z^128=c:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 c 7
   refine ⟨C z*Polynomial.X^(n/128),?_⟩
   rw[h,<-C_mul_X_pow_eq_monomial,mul_pow,<-map_pow,d,<-pow_mul,mul_left_comm,<-pow_add,
    show i+n/128*128=n by omega]
  refine ⟨0,?_⟩
  rw[zero_pow (by decide:(128:ℕ)≠0),mul_zero]
  ext j
  by_cases k:n=j
  .subst j;simp[AVl,eq]
  simp[AVl,coeff_monomial,k]
private theorem root [PerfectRing F 2] (i:ℕ) (p:F[X]):
  ∃ q:F[X],residue 128 i p=Polynomial.X^i*q^128/\128*q.natDegree<=p.natDegree:=by
 obtain ⟨q,e⟩:=Cxq i p
 refine ⟨q,e,?_⟩
 by_cases zero:q=0
 .simp[zero]
 have bound:(residue 128 i p).natDegree<=p.natDegree:=by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp[AVl,coeff_eq_zero_of_natDegree_lt hj]
 rw[e,natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ zero),
  natDegree_X_pow,natDegree_pow] at bound
 omega
private theorem project {A B XP a b c:F[X]} {i:ℕ} (p e:F[X])
 (ea:residue 128 i A=Polynomial.X^i*a^128)
 (eb:residue 128 i B=Polynomial.X^i*b^128)
 (ec:residue 128 i XP=Polynomial.X^i*c^128):
 residue 128 i (ALx A B XP (p^128) (e^128))=Polynomial.X^i*(ALx a b c p e)^128:=by
 unfold ALx
 rw[BGy,BGy,<-pow_mul,<-pow_mul,show (128*2:ℕ)=2*128 by decide,
   pow_mul,pow_mul,BQi,BQi,BQi,BQi,ea,eb,ec]
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private theorem K2 (a b c p e:F[X]):
 (ALx a b c p e)^128=ALx (a^128) (b^128) (c^128) (p^128) (e^128):=by
 unfold ALx
 rw[show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,add_pow_char_pow _ _ 2]
 ring
private theorem K5 {a b c d f g h p e N T:F[X]} (hn:e≠0)
 (q:ALx a b c p e*h+ALx d f g p e=0) (eq:p*N=e*T):
 (a*h+d)*T^2+(b*h+f)*T*N+(c*h+g)*N^2=0:=by
 apply mul_left_cancel₀ (pow_ne_zero 2 hn)
 unfold ALx at q
 linear_combination N^2*q-((a*h+d)*(p*N+e*T)+(b*h+f)*e*N)*eq
private theorem uvW {A B:F[X]} (nz:A≠0\/B≠0):
 ∃ i:ℕ,residue 128 i A≠0\/residue 128 i B≠0:=by
 have aux (x:F[X]) (nx:x≠0):residue 128 (x.natDegree%128) x≠0:=by
  intro z
  have w:=congrArg (fun p:F[X]=>p.coeff x.natDegree) z
  simp only[AVl,ite_true,coeff_zero] at w
  exact leadingCoeff_ne_zero.mpr nx w
 rcases nz with h|h
 .exact ⟨_,Or.inl (aux _ h)⟩
 exact ⟨_,Or.inr (aux _ h)⟩
theorem SQG [PerfectRing F 2] (η:BF64→+*F)
 {A B XP D E G p e:F[X]}
 (dA:A.natDegree<=453) (dB:B.natDegree<=453) (dC:XP.natDegree<=453)
 (dD:D.natDegree<=453) (dE:E.natDegree<=453) (dG:G.natDegree<=517)
 (nz:A≠0\/B≠0\/(XP≠0/\e.natDegree<=4)) (dp:p.natDegree<=65) (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (AMp:ALx A B XP (linear η ZN) 1≠0)
 (eq:ALx A B XP (p^128) (e^128)*(linear η ARO)^128+ALx D E G (p^128) (e^128)=0)
 (mix:p*ALx A B XP (linear η ZN) 1=
  e*((linear η APu)*ALx A B XP (linear η ZN) 1+ALx D E G (linear η ZN) 1)):False:=by
 obtain ⟨i,hi⟩:∃i:ℕ,residue 128 i A≠0 \/residue 128 i B≠0 \/(residue 128 i XP≠0/\e.natDegree<=4):=by
  rcases nz with a|b|⟨c,de⟩
  .obtain ⟨i,h⟩:=uvW (B:=B) (.inl a)
   exact ⟨i,by tauto⟩
  .obtain ⟨i,h⟩:=uvW (A:=A) (.inr b)
   exact ⟨i,by tauto⟩
  obtain ⟨i,h⟩:=uvW (A:=XP) (B:=XP) (.inl c)
  exact ⟨i,by tauto⟩
 obtain ⟨a,ea,da⟩:=root i A
 obtain ⟨b,eb,db⟩:=root i B
 obtain ⟨c,ec,dc⟩:=root i XP
 obtain ⟨d,ed,dd⟩:=root i D
 obtain ⟨f,ef,df⟩:=root i E
 obtain ⟨g,eg,dg⟩:=root i G
 let h:=linear η ARO
 let y:=linear η APu
 let l:=linear η ZN
 have low:ALx a b c p e*h+ALx d f g p e=0:=by
  have q:=congrArg (residue 128 i) eq
  have rz:residue 128 i (0:F[X])=0:=by ext;simp[AVl]
  rw[BGy,BQi,project _ _ ea eb ec,project _ _ ed ef eg,rz,mul_assoc,<-mul_add] at q
  have v:=(mul_eq_zero.mp q).resolve_left (pow_ne_zero i X_ne_zero)
  apply eq_zero_of_pow_eq_zero (n:=2^7)
  rw[add_pow_char_pow _ _ 2,mul_pow]
  exact v
 have up:=congrArg (fun z:F[X]=>z^(2^7)) low
 rw[add_pow_char_pow _ _ 2,mul_pow,zero_pow (by decide:(2^7:ℕ)≠0),show (2^7:ℕ)=128 by decide,
     K2,K2] at up
 let N:=ALx (a^128) (b^128) (c^128) l 1
 let T:=ALx (d^128) (f^128) (g^128) l 1
 have rel:ALx A B XP l 1*T=ALx D E G l 1*N:=by
  apply Sxv cp top (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
    (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega) (by rw[natDegree_pow];omega)
  change ALx A B XP (p^128) (e^128)*h^128+ALx D E G (p^128) (e^128)=0 at eq
  linear_combination ALx A B XP (p^128) (e^128)*up-ALx (a^128) (b^128) (c^128) (p^128) (e^128)*eq
 have link:p*N=e*(y*N+T):=by
  change p*ALx A B XP l 1=e*(y*ALx A B XP l 1+ALx D E G l 1) at mix
  apply mul_left_cancel₀ AMp
  change ALx A B XP l 1*_=ALx A B XP l 1*_
  linear_combination N*mix-e*rel
 have nn:a≠0\/b≠0:=by
  by_contra! z
  have w:residue 128 i XP≠0/\e.natDegree<=4:=by simpa [ea,eb,z.1,z.2] using hi
  have cn:c≠0:=by intro zz;apply w.1;simp [ec,zz]
  apply O85 η cn en dp w.2
  .simpa only[N,T,y,l,ALx,z.1,z.2,zero_pow (by decide:(128:ℕ)≠0),zero_mul,
    zero_add,one_pow,mul_one] using link
  simpa only[ALx,h,z.1,z.2,zero_mul,zero_add] using low
 apply SjM (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) (g:=g) η
  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) nn
 have out:=K5 en low link
 simp only[N,T,ALx,mul_one,one_pow] at out
 exact out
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
private theorem DQP {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree<=9000)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩
private theorem D13 {a b u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:325<u.natDegree) (db:b.natDegree<=325) (e:a*u+b*v=0):a=0/\b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩
private theorem K6 {A B XP D E G p e u:F[X]} [PerfectRing F 2] (η:BF64→+*F)
 (en:e≠0) (cp:IsCoprime (e^128) (p^128))
 (top:1200<max (p^128).natDegree (e^128).natDegree)
 (eu:u=linear η ZN*e^128+p^128)
 (dA:A.natDegree<=325) (dB:B.natDegree<=325) (dC:XP.natDegree<=325)
 (dD:D.natDegree<=325) (dE:E.natDegree<=325) (dG:G.natDegree<=325)
 (nz:A≠0\/B≠0\/(XP≠0/\e.natDegree<=4)) (dp:p.natDegree<=65) (cn:XP≠0)
 (eq:linear η AHY*ALx A B XP u (e^128)+ALx D E G u (e^128)=0)
 (mix:p*XP=e*G):False:=by
 let y:=linear η APu
 let h:=linear η ARO
 let l:=linear η ZN
 have dy:y.natDegree<=64:=ujC η APu 6 (by decide)
 have dl:l.natDegree<=64:=ujC η ZN 6 (by decide)
 let V:=A*l^2+B*l+XP
 let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree<=325) (db:b.natDegree<=325) (dc:c.natDegree<=325):
    (a*l^2+b*l+c).natDegree<=453:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  .apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have dv:V.natDegree<=453:=bound A B XP dA dB dC
 have dw:W.natDegree<=453:=bound D E G dD dE dG
 have dd:(D+A*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree<=453:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree<=517:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:ALx A B V l 1=XP:=by
  unfold ALx V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply SQG η (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
  dv dd de dg (by by_cases za:A=0<;>by_cases zb:B=0<;>simp [V,za,zb] at nz ⊢<;>tauto) dp en cp top
 .exact ident.symm ▸ cn
 .rw[ukN.split η] at eq
  change (y+h^128)*ALx A B XP u (e^128)+ALx D E G u (e^128)=0 at eq
  change u=l*e^128+p^128 at eu
  rw[eu] at eq
  change ALx A B V (p^128) (e^128)*h^128+ALx (D+A*y) (E+B*y) (W+V*y) (p^128) (e^128)=0
  unfold ALx at*
  rw[CharTwo.add_sq] at eq
  unfold W V
  linear_combination eq
 .change p*ALx A B V l 1=e*(y*ALx A B V l 1+ALx (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[ident]
  unfold ALx V W
  linear_combination (norm:=(ring_nf;simp [CharTwo.two_eq_zero])) mix
private theorem Gby {h x y:F[X]} (dh:h.natDegree=16384) (dy:y.natDegree<=16383)
 (eq:h*x+y=0):x=0/\y=0:=by
 have zx:x=0:=by
  by_contra nz
  have nh:h≠0:=by intro z;rw[z,natDegree_zero] at dh;omega
  have el:h*x= -y:=eq_neg_of_add_eq_zero_left eq
  have dd:=natDegree_mul nh nz
  rw[el,natDegree_neg] at dd
  omega
 exact ⟨zx,by simpa[zx] using eq⟩
private theorem u1A {a b c u v:F[X]} (un:u≠0) (cp:IsCoprime u v)
 (du:325<u.natDegree) (db:b.natDegree<=325) (dc:c.natDegree<=325)
 (eq:ALx a b c u v=0):a=0/\b=0/\c=0:=by
 unfold ALx at eq
 have div:u∣c:=(cp.pow_right (n:=2)).dvd_of_dvd_mul_right
  ⟨-(a*u+b*v),by linear_combination eq⟩
 have cz:c=0:=by
  by_contra nz
  exact (not_le.mpr du) ((natDegree_le_of_dvd div nz).trans dc)
 have e:a*u+b*v=0:=by
  apply mul_right_cancel₀ un
  rw[cz] at eq
  linear_combination eq
 obtain ⟨aa,bb⟩:=D13 un cp du db e
 exact ⟨aa,bb,cz⟩
theorem RqB [PerfectRing F 2] (η:BF64→+*F) {S:Source F} {p A B XP D E G:F[X]}
 (f:Frame S 128 16384 (linear η AHY) (linear η ZN) p)
 (C6i:5568<=S.U.natDegree) (hi:S.U.natDegree<=8384)
 (dA:A.natDegree<=325) (dB:B.natDegree<=325) (dC:XP.natDegree<=325)
 (dD:D.natDegree<=325) (dE:E.natDegree<=325) (dG:G.natDegree<=325)
 (eq:linear η AHY*ALx A B XP S.U (S.e^S.ℓ)+ALx D E G S.U (S.e^S.ℓ)=0)
 (mix:p*XP=S.e*G):
 A=0/\B=0/\XP=0/\D=0/\E=0/\G=0:=by
 let h:=linear η AHY
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=128*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (128*S.e.natDegree+64) (128*p.natDegree):=f.top
 have dh:h.natDegree=16384:=udv η AHY 14 uhw.1 uhw.2
 change h*ALx A B XP u v+ALx D E G u v=0 at eq
 by_cases lo:7488<=S.U.natDegree
 case neg=>
  have Kw:(ALx D E G u v).natDegree<=16383:=by
   have su:u.natDegree<7488:=by unfold u;omega
   have sv:v.natDegree<7488:=by omega
   unfold ALx
   apply (natDegree_add_le _ _).trans
   refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_
   .apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
   .apply natDegree_mul_le.trans
    have h:(E*u).natDegree<=E.natDegree+u.natDegree:=natDegree_mul_le
    omega
   .apply natDegree_mul_le.trans
    rw[natDegree_pow]
    omega
  obtain ⟨ab,de⟩:=Gby dh Kw eq
  obtain ⟨aa,bb,cc⟩:=u1A f.un f.AsZ (by omega) dB dC ab
  obtain ⟨dd,ee,gg⟩:=u1A f.un f.AsZ (by omega) dE dG de
  exact ⟨aa,bb,cc,dd,ee,gg⟩
 by_cases z:XP=0
 .have zg:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold ALx at eq
   rw[z,zg] at eq
   linear_combination eq
  have Kw:(D*u+E*v).natDegree<=9000:=by
   apply (natDegree_add_le _ _).trans
   apply max_le<;>apply natDegree_mul_le.trans<;>unfold u at* <;>omega
  obtain ⟨wa,wd⟩:=DQP dh Kw rel
  obtain ⟨za,zb⟩:=D13 f.un f.AsZ (by omega) dB wa
  obtain ⟨zd,ze⟩:=D13 f.un f.AsZ (by omega) dE wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have nz:A≠0\/B≠0\/(XP≠0/\S.e.natDegree<=4):=by
  by_cases sm:S.e.natDegree<=4
  .exact .inr (.inr ⟨z,sm⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! nz
  unfold ALx at eq
  rw[nz.1,nz.2] at eq
  have rel:D*u^2+((h*XP+G)*v+E*u)*v=0:=by linear_combination eq
  have MG:325<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=D13 vn f.AsZ.symm.pow_right MG dD
   (show ((h*XP+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact rel)
  obtain ⟨r,_⟩:=D13 vn f.AsZ.symm MG dE w
  exact z (DQP dh (dG.trans (by decide)) r).1
 exfalso
 have cp:IsCoprime (S.e^128) (p^128):=by
  have a:=f.AsZ.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:1200<max (p^128).natDegree (S.e^128).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply K6 (u:=S.U) η f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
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
def FWK:List BF64:=[HE 1303618024835544134,HE 5684479608514716914,HE 14794250692487772167,HE 3932708424563777137,HE 14419344604273111850,HE 17767548665829407787]
def FWL:List BF64:=[HE 15280965353600664308,HE 16603442231987070788,HE 1915903065863907817,HE 12016253143573823205,HE 7214403359884645075]
def Dgg:List BF64:=[HE 14301461738089283277,HE 5492276394380966289,HE 13628259470826628925,HE 14971874567122902241]
private theorem K3:ucw.sq ZN=plus (plus FWK (ucw.scale (HE 7912219416426136313) ZN)) (ucw.shift 7 [HE 18433010755362860723]):=by decide+kernel
private theorem K4:ucw.sq FWK=plus (plus FWL (ucw.scale (HE 1387671194695260064) ZN)) (ucw.scale (HE 13754472596262200021) FWK):=by decide+kernel
private theorem Ifg:APu=plus (plus (plus (ucw.scale (HE 12569172795180910173) ZN) (ucw.scale (HE 11811154227172110532) FWK)) (ucw.scale (HE 10876024392548676657) FWL)) Dgg:=by decide+kernel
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
 dl:l.natDegree=64
 du:u.natDegree=32
 dv:v.natDegree=16
 dz:z.natDegree=8
 low:l^2=u+C a*l+q^128
 mid:u^2=v+C b*l+C c*u
 top:y=C d*l+C e*u+C g*v+z
def basis (η:BF64→+*F):Basis (linear η ZN) (linear η APu) where
 u:=linear η FWK
 v:=linear η FWL
 z:=linear η Dgg
 q:=linear η [HE 18433010755362860723]
 a:=η (HE 7912219416426136313)
 b:=η (HE 1387671194695260064)
 c:=η (HE 13754472596262200021)
 d:=η (HE 12569172795180910173)
 e:=η (HE 11811154227172110532)
 g:=η (HE 10876024392548676657)
 dl:=udv η ZN 6 unQ.1 unQ.2
 du:=udv η FWK 5 (by decide) (by decide+kernel)
 dv:=udv η FWL 4 (by decide) (by decide+kernel)
 dz:=udv η Dgg 3 (by decide) (by decide+kernel)
 low:=by
  unfold linear
  rw[<-lsq,K3,Agc,Agc,A4J,BXK]
  rfl
 mid:=by
  unfold linear
  rw[<-lsq,K4,Agc,Agc,A4J,A4J]
  rfl
 top:=by
  unfold linear
  conv=>lhs;rw[Ifg,Agc,Agc,Agc,A4J,A4J,A4J]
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
def BmZ (P:F[X]->Prop) (u b:F[X]):Prop:=∃p q:F[X],P p/\ P q/\ b=p+q*u
structure EXx (P:F[X]->Prop):Prop where
 zero:P 0
 add:∀{a b},P a->P b->P (a+b)
 sc:∀{a b},P a->Flat b->P (a*b)
theorem Bcf:EXx (Flat (F:=F)):=by
 constructor
 .exact ⟨0,by simp⟩
 .rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
  exact ⟨a+b,(add_pow_char_pow a b 2 7).symm⟩
 rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
 exact ⟨a*b,(mul_pow _ _ _).symm⟩
namespace EXx
variable {P:F[X]->Prop} (h:EXx P) {x u:F[X]}
include h
theorem lift (hx:P x) (u:F[X]):BmZ P u x:=⟨x,0,hx,h.zero,by ring⟩
theorem times (hx:P x) (u:F[X]):BmZ P u (x*u):=⟨0,x,h.zero,hx,by ring⟩
theorem Ow (u:F[X]):EXx (BmZ P u):=by
 constructor
 .exact h.lift h.zero u
 .rintro _ _ ⟨a,b,ha,hb,rfl⟩ ⟨c,d,hc,hd,rfl⟩
  exact ⟨a+c,b+d,h.add ha hc,h.add hb hd,by ring⟩
 rintro _ t ⟨a,b,ha,hb,rfl⟩ ht
 exact ⟨a*t,b*t,h.sc ha ht,h.sc hb ht,by ring⟩
theorem scale [PerfectRing F 2] (hx:P x) (a:F):P (C a*x):=by
 rw[mul_comm]
 apply h.sc hx
 let b:=((frobeniusEquiv F 2).symm^[7]) a
 have hba:b^128=a:=iterate_frobeniusEquiv_symm_pow_p_pow F 2 a 7
 exact ⟨C b,by rw[<-map_pow,hba]⟩
end EXx
def DPr (P:F[X]->Prop) (d:ℕ):Prop:=∀{p},P p ->d∣p.natDegree
theorem GSw:DPr (Flat (F:=F)) 128:=by
 rintro _ ⟨p,rfl⟩
 rw[natDegree_pow]
 exact dvd_mul_right _ _
theorem DPr.down {P:F[X]->Prop} {d:ℕ} (hd:0<d)
 (h:DPr P (2*d)) (u:F[X]) (du:u.natDegree=d):DPr (BmZ P u) d:=by
 rintro _ ⟨a,b,ha,hb,rfl⟩
 obtain ⟨x,hx⟩:=h ha
 obtain ⟨y,hy⟩:=h hb
 by_cases z:b=0
 .rw[z,zero_mul,add_zero,hx]
  exact ⟨2*x,by ring⟩
 have nu:u≠0:=by intro eq;rw[eq,natDegree_zero] at du;omega
 have db:(b*u).natDegree=d*(2*y+1):=by rw[natDegree_mul z nu,du,hy];ring
 have da:a.natDegree=d*(2*x):=by rw[hx];ring
 have ne:a.natDegree≠(b*u).natDegree:=by
  rw[da,db]
  exact fun e=>by have:=Nat.eq_of_mul_eq_mul_left hd e;omega
 rcases lt_or_gt_of_ne ne with lt|gt
 .rw[natDegree_add_eq_right_of_natDegree_lt lt,db];exact dvd_mul_right _ _
 rw[natDegree_add_eq_left_of_natDegree_lt gt,da];exact dvd_mul_right _ _
variable {l y:F[X]} (s:Basis l y)
abbrev L1 (l:F[X]):F[X]->Prop:=BmZ Flat l
abbrev L2 {l y:F[X]} (s:Basis l y):F[X]->Prop:=BmZ (L1 l) s.u
abbrev L3 {l y:F[X]} (s:Basis l y):F[X]->Prop:=BmZ (L2 s) s.v
theorem Daw (l:F[X]):EXx (L1 l):=Bcf.Ow l
theorem DE0:EXx (L2 s):=(Daw l).Ow s.u
theorem DE1:EXx (L3 s):=(DE0 s).Ow s.v
theorem Jry:DPr (L2 s) 32:=
 DPr.down (d:=32) (by decide) (DPr.down (d:=64) (by decide) GSw l s.dl) s.u s.du
theorem IDv:DPr (L3 s) 16:=DPr.down (d:=16) (by decide) (Jry s) s.v s.dv
variable [PerfectRing F 2]
theorem Ia9 {a:F[X]} (ha:L1 l a):L2 s (a*l^2):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have T:L1 l (c+d*l):=⟨_,_,hc,hd,rfl⟩
 have hh:=Daw l
 have h2:=DE0 s
 have L:L2 s ((c+d*l)*l):=by
  have m:=hh.add (Bcf.times hc l)
    (hh.add (hh.scale (Bcf.times hd l) s.a)
      (Bcf.lift (Bcf.sc hd (show Flat (s.q^128) from ⟨_,rfl⟩)) l))
  convert h2.add (hh.lift m s.u) (hh.times (Bcf.lift hd l) s.u) using 1
  linear_combination d*s.low
 rw[s.low,mul_add,mul_add,mul_left_comm (c+d*l) (C s.a)]
 exact h2.add (h2.add (hh.times T s.u) (h2.scale L s.a))
  (hh.lift (hh.sc T (show Flat (s.q^128) from ⟨_,rfl⟩)) s.u)
theorem HZs {a:F[X]} (ha:L1 l a):L2 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_assoc,<-sq]
 exact (DE0 s).add ((Daw l).lift (Bcf.times hc l) s.u)
   (Ia9 s (Bcf.lift hd l))
theorem FG4 {a:F[X]} (ha:L2 s a):L3 s (a*s.u):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 have h1:=Daw l
 have h2:=DE0 s
 have h3:=DE1 s
 rw[add_mul,mul_assoc,<-sq,s.mid,mul_add,mul_add,mul_left_comm d (C s.b),mul_left_comm d (C s.c)]
 exact h3.add (h2.lift (h1.times hc s.u) s.v)
  (h3.add (h3.add (h2.times (h1.lift hd s.u) s.v)
   (h2.lift (h2.scale (HZs s hd) s.b) s.v))
    (h2.lift (h2.scale (h1.times hd s.u) s.c) s.v))
theorem HXa {a:F[X]} (ha:L2 s a):L3 s (a*l):=by
 obtain ⟨c,d,hc,hd,rfl⟩:=ha
 rw[add_mul,mul_right_comm d s.u l]
 exact (DE1 s).add ((DE0 s).lift (HZs s hc) s.v) (FG4 s (HZs s hd))
def AMB (a b c d x w:F[X]):F[X]:=a*x^3+b*x^2*w+c*x*w^2+d*w^3
theorem Ic2 {a b c d:F[X]} (ha:Flat a) (hb:Flat b) (hc:Flat c) (hd:Flat d):
 L2 s (AMB a b c d l 1):=by
 have m:L1 l (b+a*l):=⟨_,_,hb,ha,rfl⟩
 have n:L1 l (d+c*l):=⟨_,_,hd,hc,rfl⟩
 convert (DE0 s).add (Ia9 s m) ((Daw l).lift n s.u) using 1
 unfold AMB
 ring
theorem Ofc {n t:F[X]} (hn:L2 s n) (ht:L2 s t):
 ∃b:F[X],L3 s b/\ y*n+t=s.z*n+b:=by
 have h:=DE1 s
 refine ⟨_,h.add (h.add (h.add (h.scale (HXa s hn) s.d)
  (h.scale (FG4 s hn) s.e)) (h.scale ((DE0 s).times hn s.v) s.g))
  ((DE0 s).lift ht s.v),?_⟩
 linear_combination n*s.top
theorem C2U {n t p e:F[X]} (hn:L2 s n) (ht:L2 s t)
 (nn:n≠0) (en:e≠0) (eq:p*n=e*(y*n+t)):
 ∃i:ℕ,p.natDegree=e.natDegree+8*i/\ 0< i:=by
 obtain ⟨b,hb,ee⟩:=Ofc s hn ht
 have zn:s.z≠0:=by intro q;have:=s.dz;rw[q,natDegree_zero] at this;omega
 have dz:(s.z*n).natDegree=8+n.natDegree:=by rw[natDegree_mul zn nn,s.dz]
 have dn:32∣n.natDegree:=Jry s hn
 have db:16∣b.natDegree:=IDv s hb
 have ne:(s.z*n).natDegree≠b.natDegree:=by omega
 have step:8∣(s.z*n+b).natDegree/\ 8+n.natDegree<=(s.z*n+b).natDegree:=by
  rcases lt_or_gt_of_ne ne with lt|gt
  .rw[natDegree_add_eq_right_of_natDegree_lt lt];omega
  rw[natDegree_add_eq_left_of_natDegree_lt gt];omega
 have AMp:s.z*n+b≠0:=by intro q;rw[q,natDegree_zero] at step;omega
 rw[ee] at eq
 have pn:p≠0:=left_ne_zero_of_mul (eq.symm ▸ mul_ne_zero en AMp)
 have h:=congrArg Polynomial.natDegree eq
 rw[natDegree_mul pn nn,natDegree_mul en AMp] at h
 exact ⟨(p.natDegree-e.natDegree)/8,by omega,by omega⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG.R67
end UnitTower67
