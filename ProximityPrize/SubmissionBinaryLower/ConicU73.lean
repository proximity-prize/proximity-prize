import ProximityPrize.SubmissionBinaryLower.ProjectU73
set_option Elab.async false
set_option linter.all false
section UnitLayer67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.DE.A73
open Polynomial Fq J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]
private lemma glJ{h x y:F[X]}(d:h.natDegree=65536)(dy:y.natDegree<=47000)
 (a:h*x+y=0):x=0/\y=0:=by
 have b:x=0:=by
  by_contra g
  have f:h≠0:=by intro z;rw[z,natDegree_zero] at d;omega
  have e:h*x= -y:=eq_neg_of_add_eq_zero_left a
  have c:=natDegree_mul f g
  rw[e,natDegree_neg] at c
  omega
 exact⟨b,by simpa[b] using a⟩
private lemma dHq{a b u v:F[X]}(g:u≠0)(d:IsCoprime u v)
 (du:6235<u.natDegree)(db:b.natDegree<=6235)(e:a*u+b*v=0):a=0/\b=0:=by
 have f:u∣b:=d.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra c
  exact(not_le.mpr du) ((natDegree_le_of_dvd f c).trans db)
 rw[z,zero_mul,add_zero] at e
 exact⟨(mul_eq_zero.mp e).resolve_right g,z⟩
private lemma k33{A B C₀ D E G p e u:F[X]} [PerfectRing F 2](η:BF64 →+* F)(g:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 (O:e≠0)(v:IsCoprime (e^32) (p^32))
 (top:12800<max (p^32).natDegree (e^32).natDegree)
 (s:u=linear η anF*e^32+p^32)
 (q:A.natDegree<=6235)(r:B.natDegree<=6235)(w:C₀.natDegree<=6235)
 (x:D.natDegree<=6235)(z:E.natDegree<=6235)(C:G.natDegree<=6235)
 (P:A≠0\/B≠0\/(C₀≠0/\e.natDegree<=500))(M:p.natDegree<=1247)(k:e.natDegree<=1202)(n:(e.natDegree<=600\/e.natDegree+54<=p.natDegree)\/Balanced81∧((linear η aFZ*e+p)*e).derivative≠0)(j:808<=max p.natDegree e.natDegree)(t:C₀≠0)
 (m:linear η aFZ*VT A B C₀ u (e^32)+VT D E G u (e^32)=0)
 (o:p*C₀=e*G):False:=by
 let y:=linear η akR
 let h:=linear η aph
 let l:=linear η anF
 have U:y.natDegree<=16:=ujC η akR 4 (by decide)
 have S:l.natDegree<=16:=ujC η anF 4 (by decide)
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have d (a b c:F[X])(da:a.natDegree<=6235)(db:b.natDegree<=6235)(dc:c.natDegree<=6235):
    (a*l^2+b*l+c).natDegree<=6267:=by
  apply(natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have N:V.natDegree<=6267:=d A B C₀ q r w
 have T:W.natDegree<=6267:=d D E G x z C
 have H:(D+A*y).natDegree<=6267:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have I:(E+B*y).natDegree<=6267:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have J:(W+V*y).natDegree<=6283:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have f:VT A B V l 1=C₀:=by
  unfold VT V
  ring_nf
  simp[CharTwo.two_eq_zero]
 apply ftV η g (by exact q.trans (by decide)) (by exact r.trans (by decide))
  N H I J (by by_cases Q:A=0<;>by_cases R:B=0<;>simp[V,Q,R] at P ⊢<;>tauto) M k n j O v top
 ·exact f.symm ▸ t
 ·rw[bdT η] at m
  change (y+h^32)*VT A B C₀ u (e^32)+VT D E G u (e^32)=0 at m
  change u=l*e^32+p^32 at s
  rw[s] at m
  change VT A B V (p^32) (e^32)*h^32+VT (D+A*y) (E+B*y) (W+V*y) (p^32) (e^32)=0
  unfold VT at *
  rw[CharTwo.add_sq] at m
  unfold W V
  linear_combination m
 ·change p*VT A B V l 1=e*(y*VT A B V l 1+VT (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[f]
  unfold VT V W
  linear_combination (norm:=(ring_nf;simp[CharTwo.two_eq_zero])) o
lemma foa[PerfectRing F 2](η:BF64 →+* F)(c:uz1 ((algebraMap F (AlgebraicClosure F)).comp η)){S:Source F}{p A B C₀ D E G:F[X]}
 (f:Frame S 32 65536 (linear η aFZ) (linear η anF) p)
 (Q:25856<=S.U.natDegree)(P:S.U.natDegree<=39904)(o:S.e.natDegree<=1202)
 (k:(S.e.natDegree<=600\/S.e.natDegree+54<=p.natDegree)\/Balanced81∧(S.J*S.e).derivative≠0)
 (J:A.natDegree<=6235)(q:B.natDegree<=6235)(M:C₀.natDegree<=6235)
 (s:D.natDegree<=6235)(n:E.natDegree<=6235)(x:G.natDegree<=6235)
 (b:linear η aFZ*VT A B C₀ S.U (S.e^S.ℓ)+VT D E G S.U (S.e^S.ℓ)=0)
 (d:p*C₀=S.e*G):
 A=0/\B=0/\C₀=0/\D=0/\E=0/\G=0:=by
 let h:=linear η aFZ
 let u:=S.U
 let v:=S.e^S.ℓ
 have C:v≠0:=pow_ne_zero _ f.en
 have O:v.natDegree=32*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have y:h.natDegree=65536:=Kt η aFZ 16 (by decide) (by decide+kernel)
 change h*VT A B C₀ u v+VT D E G u v=0 at b
 by_cases z:C₀=0
 ·have H:G=0:=by rw[z,mul_zero] at d;exact(mul_eq_zero.mp d.symm).resolve_left f.en
  have g:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold VT at b
   rw[z,H] at b
   linear_combination b
  have m:(D*u+E*v).natDegree<=47000:=by
   apply(natDegree_add_le _ _).trans
   apply max_le<;>apply natDegree_mul_le.trans<;>unfold u at *<;>omega
  obtain⟨wa,wd⟩:=glJ y m g
  obtain⟨za,zb⟩:=dHq f.un f.redU (by omega) q wa
  obtain⟨zd,ze⟩:=dHq f.un f.redU (by omega) n wd
  exact⟨za,zb,z,zd,ze,H⟩
 have l:A≠0\/B≠0\/(C₀≠0/\S.e.natDegree<=500):=by
  by_cases N:S.e.natDegree<=500
  ·exact .inr (.inr ⟨z,N⟩)
  suffices A≠0\/B≠0 from by tauto
  by_contra! l
  unfold VT at b
  rw[l.1,l.2] at b
  have g:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination b
  have j:6235<v.natDegree:=by omega
  obtain⟨w,zd⟩:=dHq C f.redU.symm.pow_right j s
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact g)
  obtain⟨r,_⟩:=dHq C f.redU.symm j n w
  exact z (glJ y (x.trans (by decide)) r).1
 exfalso
 have I:IsCoprime (S.e^32) (p^32):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:12800<max (p^32).natDegree (S.e^32).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply k33 (u:=S.U) η c f.en I top (by simpa only[f.len] using f.eu)
  J q M s n x l (by omega) o (by rwa[f.ej] at k) (by omega) z _ d
 unfold v at b
 rwa[f.len] at b
end
end ProximityPrize.SubmissionBinaryLower.DE.A73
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
open Fq J65 A73
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK aFZ
local notation "loK" => linear ηK anF
private lemma k4a(g:uz1 ((jK).comp ηK))(f:Frame S 32 65536 hiK loK p)
 (E:25856<=S.U.natDegree)(D:S.U.natDegree<=39904)(o:S.e.natDegree<=1202)
 (m:(S.e.natDegree<=600\/S.e.natDegree+54<=p.natDegree)\/Balanced81∧(S.J*S.e).derivative≠0)
 (s:max S.e.natDegree p.natDegree<=1247)
 {B:ℕ}(c:1247+6235<=B)(H:¬Witness S B)
 (w:Fin 3->Bool->K[X])(d:∀j i,(w j i).natDegree<=6235)
 (h:(∑j:Fin 3,(w j true+hiK*w j false)*(S.e^S.ℓ)^j.val*S.U^(2-j.val))=0):
 ∀j i,w j i=0:=by
 let v:=S.e^S.ℓ
 change (∑j:Fin 3,(w j true+hiK*w j false)*v^j.val*S.U^(2-j.val))=0 at h
 rw[Fin.sum_univ_three] at h
 change (w 0 true+hiK*w 0 false)*v^0*S.U^2+
  (w 1 true+hiK*w 1 false)*v^1*S.U^1+(w 2 true+hiK*w 2 false)*v^2*S.U^0=0 at h
 have l:S.U∣w 2 true+hiK*w 2 false:=by
  apply(f.redU.pow_right (n:=2)).dvd_of_dvd_mul_right
  refine⟨-((w 0 true+hiK*w 0 false)*S.U+(w 1 true+hiK*w 1 false)*v),?_⟩
  change _*v^2=_
  linear_combination h
 have q:p*w 2 false=S.e*w 2 true:=by
  let a:=w 2 true
  let b:=w 2 false
  have t:=d 2 true
  have u:=d 2 false
  change a.natDegree<=6235 at t
  change b.natDegree<=6235 at u
  change S.U∣a+hiK*b at l
  have h:S.e*a-p*b=S.e*(a+hiK*b)-S.J*b:=by rw[f.ej];ring
  have k:S.e*a-p*b=0:=by
   by_contra G
   apply H
   apply f.witness
   refine⟨1,by decide,_,G,?_,?_⟩
   ·rw[Nat.mul_one]
    exact Nat.lt_succ_of_le (le_trans (natDegree_sub_le _ _) (max_le
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_left _ _).trans s) t).trans c))
      (natDegree_mul_le.trans ((Nat.add_le_add ((le_max_right _ _).trans s) u).trans c))))
   intro R _ _ σ x y nil A C _
   rw[pow_one] at nil
   rw[nil,add_zero,h]
   obtain⟨z,hz⟩:=l
   rw[hz]
   change (S.e*(S.U*z)-S.J*b).eval₂ σ x=_
   rw[eval₂_sub,eval₂_mul,eval₂_mul,eval₂_mul,A,C,zero_mul,zero_mul,mul_zero,sub_zero]
  exact(sub_eq_zero.mp k).symm
 have r:hiK*VT (w 0 false) (w 1 false) (w 2 false) S.U v+
   VT (w 0 true) (w 1 true) (w 2 true) S.U v=0:=by
  unfold VT
  linear_combination h
 obtain⟨z0,z1,z2,z3,z4,z5⟩:=foa ηK g f E D o m (d 0 false) (d 1 false) (d 2 false)
   (d 0 true) (d 1 true) (d 2 true) r q
 intro j i
 fin_cases j<;>cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5
lemma Frame.lPa(a:uz1 ((jK).comp ηK))(f:Frame S 32 65536 hiK loK p)
 (lo:25856<=S.U.natDegree)(hi:S.U.natDegree<=39904)(m:S.e.natDegree<=1202)
 (h:(S.e.natDegree<=600\/S.e.natDegree+54<=p.natDegree)\/Balanced81∧(S.J*S.e).derivative≠0)
 (k n c r B:ℕ)(P:k<=6235)(Q:n=2)(O:c<=1247)
 (l:max S.e.natDegree p.natDegree<=c)
 (b:1247+6235<=B)(s:0<r)(wa:r<=32)
 (high:65536+k+n*S.U.natDegree<(B+1)*r)
 (d:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have F:(hiK).natDegree=65536:=Kt ηK aFZ 16 (by decide) (by decide+kernel)
 by_contra A
 have M:GQ S 1 0 c (1:K[X]):=by
  refine⟨OX S.e,(aev S.e).trans ((le_max_left _ _).trans l),?_⟩
  intro R _ _ σ x y nil o V he
  rw[map_one,ajZ,pow_one,pow_zero,mul_one,one_mul]
 have N:GQ S 1 0 c hiK:=by
  refine⟨OX S.e*C hiK-OX p,?_,?_⟩
  ·apply(natDegree_sub_le _ _).trans
   apply le_trans _ l
   apply max_le_max _ (aev p)
   exact natDegree_mul_le.trans (by simpa using Nat.add_le_add (aev S.e) (natDegree_C hiK).le)
  intro R _ _ σ x y nil o V he
  rw[f.ej,eval₂_add,eval₂_mul] at o
  simp only[pow_one,pow_zero,one_mul,map_sub,map_mul,ajZ,ats]
  change S.e.eval₂ σ x*((hiK).eval₂ σ (x+y))=_
  rw[f.high R σ x y]
  linear_combination o
 obtain⟨_,_,pu,pv⟩:=f.pack (le_refl _)
 have J:(S.e^S.ℓ).natDegree<=S.U.natDegree:=by rw[natDegree_pow,f.len,f.top];omega
 let v:=S.e^S.ℓ
 let I:=Bool×Fin (k+1)
 let H (i:I):K[X]:=pick 1 hiK i.1*Polynomial.X^i.2.val
 let R (z:Fin (n+1)×I):=H z.2*v^z.1.val*S.U^(n-z.1.val)
 have pk (z:Fin (n+1)×I):GQ S 1 (n*S.ℓ) (c+k) (R z):=by
  have p0:GQ S 1 0 c (pick 1 hiK z.2.1):=by unfold pick;split;exact M;exact N
  have p1:GQ S 1 0 (c+k) (H z.2):=(p0.shift z.2.2.val).raise
    (Nat.add_le_add_left (Nat.le_of_lt_succ z.2.2.isLt) c)
  have u:=(p1.mul (pv.pow z.1.val)).mul (pu.pow (n-z.1.val))
  simp only[mul_zero,add_zero,zero_add] at u
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)] at u
  exact u
 have top (z:Fin (n+1)×I):(R z).natDegree<=65536+k+n*S.U.natDegree:=by
  have E:(pick (1:K[X]) hiK z.2.1).natDegree<=65536:=by unfold pick;split;simp;exact F.le
  have G:(H z.2).natDegree<=65536+k:=natDegree_mul_le.trans
    (Nat.add_le_add E (by rw[natDegree_X_pow];omega))
  apply natDegree_mul_le.trans
  apply(Nat.add_le_add natDegree_mul_le le_rfl).trans
  rw[add_assoc,natDegree_pow,show (S.U^(n-z.1.val)).natDegree=(n-z.1.val)*S.U.natDegree by rw[natDegree_pow]]
  refine Nat.add_le_add G ((Nat.add_le_add (Nat.mul_le_mul_left _ J) le_rfl).trans ?_)
  rw[<-add_mul,Nat.add_sub_of_le (show z.1.val<=n by omega)]
 have q (u:Fin (n+1)×I->K)(ne:u≠0):(∑ z,C (u z)*R z)≠0:=by
  let W (j:Fin (n+1)):=∑i:I,C (u (j,i))*H i
  let w (j:Fin (n+1))(i:Bool):=row (fun z:Fin (k+1)=>u (j,i,z))
  have T (j):W j=w j true+hiK*w j false:=by
   change (∑i:Bool×Fin (k+1),C (u (j,i))*H i)=_
   rw[Fintype.sum_prod_type,Fintype.sum_bool]
   simp only[H,pick,ite_true,Bool.false_eq_true,ite_false,one_mul,w,row,Finset.mul_sum]
   apply congrArg (_ + ·)
   apply Finset.sum_congr rfl
   intro i _
   ring
  intro zero
  have D:(∑j:Fin (n+1),W j*v^j.val*S.U^(n-j.val))=0:=by
   rw[<-zero,Fintype.sum_prod_type]
   apply Finset.sum_congr rfl
   intro j _
   unfold W
   rw[Finset.sum_mul,Finset.sum_mul]
   apply Finset.sum_congr rfl
   intro i _
   simp only[R,mul_assoc]
  simp only[T] at D
  subst n
  have z:=k4a a f lo hi m h (l.trans O) b A w
   (fun _ _=>(arF _).trans P) D
  apply ne
  funext ⟨j,i,t⟩
  exact row_zero _ (z j i) t
 have nc:(c+k+1)*r<Fintype.card (Fin (n+1)×I):=by
  simpa only[I,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
 obtain⟨g,gn,dg,hg⟩:=atq S R 1 (n*S.ℓ) (c+k) r _ pk top q (by rwa[f.len]) nc
 exact A (f.witness ⟨r,s,g,gn,dg.trans_lt high,hg⟩)
