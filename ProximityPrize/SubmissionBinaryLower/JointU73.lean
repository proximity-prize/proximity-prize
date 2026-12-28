import ProximityPrize.SubmissionBinaryLower.ProjectU73
import ProximityPrize.SubmissionBinaryLower.BinPack35
set_option linter.all false
set_option Elab.async false
section
section UnitLayer67
section EarlierProof
set_option maxHeartbeats 4000000
set_option maxRecDepth 6600
namespace ProximityPrize.SubmissionBinaryLower.ucG.A73
open Polynomial ucw J65
open scoped BigOperators Classical
noncomputable section
variable {F:Type} [Field F] [CharP F 2]

private theorem gap67 {h x y:F[X]} (dh:h.natDegree=65536) (dy:y.natDegree≤45000)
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
 (du:6000<u.natDegree) (db:b.natDegree≤6000) (e:a*u+b*v=0):a=0∧b=0:=by
 have dv:u∣b:=cp.dvd_of_dvd_mul_right ⟨-a,by linear_combination e⟩
 have z:b=0:=by
  by_contra bn
  exact (not_le.mpr du) ((natDegree_le_of_dvd dv bn).trans db)
 rw[z,zero_mul,add_zero] at e
 exact ⟨(mul_eq_zero.mp e).resolve_right un,z⟩

private theorem uAm1 {A B C₀ D E G p e u:F[X]} [PerfectRing F 2] (η:BF64 →+* F) (block:uz1 ((algebraMap F (AlgebraicClosure F)).comp η))
 (en:e≠0) (cp:IsCoprime (e^32) (p^32))
 (top:12800<max (p^32).natDegree (e^32).natDegree)
 (eu:u=linear η low3*e^32+p^32)
 (dA:A.natDegree≤6000) (dB:B.natDegree≤6000) (dC:C₀.natDegree≤6000)
 (dD:D.natDegree≤6000) (dE:E.natDegree≤6000) (dG:G.natDegree≤6000)
 (nz:A≠0∨B≠0∨(C₀≠0∧e.natDegree≤500)) (dp:p.natDegree≤1200) (de67:e.natDegree≤500) (large:1000≤max p.natDegree e.natDegree) (cn:C₀≠0)
 (eq:linear η high3*form65 A B C₀ u (e^32)+form65 D E G u (e^32)=0)
 (mix:p*C₀=e*G):False:=by
 let y:=linear η rowY
 let h:=linear η rowH
 let l:=linear η low3
 have dy:y.natDegree≤16:=ujC η rowY 4 (by decide)
 have dl:l.natDegree≤16:=ujC η low3 4 (by decide)
 let V:=A*l^2+B*l+C₀
 let W:=D*l^2+E*l+G
 have bound (a b c:F[X]) (da:a.natDegree≤6000) (db:b.natDegree≤6000) (dc:c.natDegree≤6000):
    (a*l^2+b*l+c).natDegree≤6032:=by
  apply (natDegree_add_le _ _).trans
  refine max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (by omega)
  ·apply natDegree_mul_le.trans;rw[natDegree_pow];omega
  apply natDegree_mul_le.trans;omega
 have dv:V.natDegree≤6032:=bound A B C₀ dA dB dC
 have dw:W.natDegree≤6032:=bound D E G dD dE dG
 have dd:(D+A*y).natDegree≤6032:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have de:(E+B*y).natDegree≤6032:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have dg:(W+V*y).natDegree≤6048:=(natDegree_add_le _ _).trans
  (max_le (by omega) (natDegree_mul_le.trans (by omega)))
 have ident:form65 A B V l 1=C₀:=by
  unfold form65 V
  ring_nf
  simp [CharTwo.two_eq_zero]
 apply uAiS η block (by exact dA.trans (by decide)) (by exact dB.trans (by decide))
  dv dd de dg (by by_cases za:A=0 <;> by_cases zb:B=0 <;> simp [V,za,zb] at nz ⊢ <;> tauto) dp de67 large en cp top
 ·exact ident.symm ▸ cn
 ·rw[high67 η] at eq
  change (y+h^32)*form65 A B C₀ u (e^32)+form65 D E G u (e^32)=0 at eq
  change u=l*e^32+p^32 at eu
  rw[eu] at eq
  change form65 A B V (p^32) (e^32)*h^32+form65 (D+A*y) (E+B*y) (W+V*y) (p^32) (e^32)=0
  unfold form65 at *
  rw[CharTwo.add_sq] at eq
  unfold W V
  linear_combination eq
 ·change p*form65 A B V l 1=e*(y*form65 A B V l 1+form65 (D+A*y) (E+B*y) (W+V*y) l 1)
  rw[ident]
  unfold form65 V W
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) mix

theorem uAbE [PerfectRing F 2] (η:BF64 →+* F) (block:uz1 ((algebraMap F (AlgebraicClosure F)).comp η)) {S:Source F} {p A B C₀ D E G:F[X]}
 (f:Frame S 32 65536 (linear η high3) (linear η low3) p)
 (lo:32000≤S.U.natDegree) (hi:S.U.natDegree≤38000) (den:S.e.natDegree≤500)
 (dA:A.natDegree≤6000) (dB:B.natDegree≤6000) (dC:C₀.natDegree≤6000)
 (dD:D.natDegree≤6000) (dE:E.natDegree≤6000) (dG:G.natDegree≤6000)
 (eq:linear η high3*form65 A B C₀ S.U (S.e^S.ℓ)+form65 D E G S.U (S.e^S.ℓ)=0)
 (mix:p*C₀=S.e*G):
 A=0∧B=0∧C₀=0∧D=0∧E=0∧G=0:=by
 let h:=linear η high3
 let u:=S.U
 let v:=S.e^S.ℓ
 have vn:v≠0:=pow_ne_zero _ f.en
 have dv:v.natDegree=32*S.e.natDegree:=by unfold v;rw[natDegree_pow,f.len]
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*p.natDegree):=f.top
 have dh:h.natDegree=65536:=udv η high3 16 (by decide) (by decide +kernel)
 change h*form65 A B C₀ u v+form65 D E G u v=0 at eq
 by_cases z:C₀=0
 ·have zg:G=0:=by rw[z,mul_zero] at mix;exact (mul_eq_zero.mp mix.symm).resolve_left f.en
  have rel:h*(A*u+B*v)+(D*u+E*v)=0:=by
   apply mul_right_cancel₀ (show u≠0 from f.un)
   unfold form65 at eq
   rw[z,zg] at eq
   linear_combination eq
  have cap:(D*u+E*v).natDegree≤45000:=by
   apply (natDegree_add_le _ _).trans
   apply max_le <;> apply natDegree_mul_le.trans <;> unfold u at * <;> omega
  obtain ⟨wa,wd⟩:=gap67 dh cap rel
  obtain ⟨za,zb⟩:=pair67 f.un f.redU (by omega) dB wa
  obtain ⟨zd,ze⟩:=pair67 f.un f.redU (by omega) dE wd
  exact ⟨za,zb,z,zd,ze,zg⟩
 have nz:A≠0∨B≠0∨(C₀≠0∧S.e.natDegree≤500):=by
  by_cases sm:S.e.natDegree≤500
  ·exact .inr (.inr ⟨z,sm⟩)
  suffices A≠0∨B≠0 from by tauto
  by_contra! nz
  unfold form65 at eq
  rw[nz.1,nz.2] at eq
  have rel:D*u^2+((h*C₀+G)*v+E*u)*v=0:=by linear_combination eq
  have cut:6000<v.natDegree:=by omega
  obtain ⟨w,zd⟩:=pair67 vn f.redU.symm.pow_right cut dD
   (show ((h*C₀+G)*v+E*u)*v+D*u^2=0 by rw[add_comm];exact rel)
  obtain ⟨r,_⟩:=pair67 vn f.redU.symm cut dE w
  exact z (gap67 dh (dG.trans (by decide)) r).1
 exfalso
 have cp:IsCoprime (S.e^32) (p^32):=by
  have a:=f.redU.symm
  rw[f.eu,f.len,IsCoprime.mul_add_right_right_iff] at a
  exact a
 have top:12800<max (p^32).natDegree (S.e^32).natDegree:=by rw[natDegree_pow,natDegree_pow];omega
 apply uAm1 (u:=S.U) η block f.en cp top (by simpa only[f.len] using f.eu)
  dA dB dC dD dE dG nz (by omega) (by omega) (by omega) z _ mix
 unfold v at eq
 rwa[f.len] at eq
end
end ProximityPrize.SubmissionBinaryLower.ucG.A73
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


open ucw J65 A73
local notation "ηK" => (algebraMap BF64 K)
local notation "hiK" => linear ηK high3
local notation "loK" => linear ηK low3
private theorem uAnM (block:uz1 ((jK).comp ηK)) (f:Frame S 32 65536 hiK loK p)
 (lo:32000≤S.U.natDegree) (hi:S.U.natDegree≤38000) (den:S.e.natDegree≤500)
 (cc:max S.e.natDegree p.natDegree≤1200)
 {B:ℕ} (cheap:1200+6000≤B) (no:¬Witness S B)
 (w:Fin 3→Bool→K[X]) (dw:∀j i,(w j i).natDegree≤6000)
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
  change a.natDegree≤6000 at da
  change b.natDegree≤6000 at db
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
 obtain ⟨z0,z1,z2,z3,z4,z5⟩:=uAbE ηK block f lo hi den (dw 0 false) (dw 1 false) (dw 2 false)
   (dw 0 true) (dw 1 true) (dw 2 true) rel mix
 intro j i
 fin_cases j <;> cases i
 ·exact z0
 ·exact z3
 ·exact z1
 ·exact z4
 ·exact z2
 ·exact z5

theorem Frame.uCDd (block:uz1 ((jK).comp ηK)) (f:Frame S 32 65536 hiK loK p)
 (lo:32000≤S.U.natDegree) (hi:S.U.natDegree≤38000) (den:S.e.natDegree≤500)
 (k n c r B:ℕ) (ek:k≤6000) (ene:n=2) (ec:c≤1200)
 (cc:max S.e.natDegree p.natDegree≤c)
 (cheap:1200+6000≤B) (pos:0<r) (low:r≤32)
 (high:65536+k+n*S.U.natDegree<(B+1)*r)
 (count:(c+k+1)*r<(n+1)*(2*(k+1))):Witness S B:=by
 have hd:(hiK).natDegree=65536:=udv ηK high3 16 (by decide) (by decide +kernel)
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
 have top (z:Fin (n+1) × I):(R z).natDegree≤65536+k+n*S.U.natDegree:=by
  have d0:(pick (1:K[X]) hiK z.2.1).natDegree≤65536:=by unfold pick;split;simp;exact hd.le
  have d1:(H z.2).natDegree≤65536+k:=natDegree_mul_le.trans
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
  have z:=uAnM block f lo hi den (cc.trans ec) cheap no w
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
end
section
section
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
theorem uCRW (small:A73.uz1 ((algebraMap K L).comp emb)) (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (J e:K[X]) (jn:J≠0) (en:e≠0)
  (gd:A.secondG B=J^(2^3)) (ed:B.den=e^(2^3))
  (num:2^3*J.natDegree=524288+B.den.natDegree)
  (sites:Finset L):
  let U:=alphaY (C A.eta) B.num B.den

  let m:=Mass (A.secondG B) U sites
  m≤(U.natDegree:ℤ) ∧
  (U.natDegree≤32000 ∨ 38000≤U.natDegree ∨ 4000≤B.den.natDegree ∨
    (32000≤U.natDegree ∧ U.natDegree≤38000 ∧ B.den.natDegree≤4000 ∧
      5*m≤71536+2*(U.natDegree:ℤ))):=by
 intro U m
 obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 3 J e jn en gd ed num sites low3 high3 65536
  (by decide) (udv emb low3 4 (by decide) (by decide +kernel)) split3
 change S.U.natDegree=U.natDegree at dy
 change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
 have t:S.U.natDegree=max (32*S.e.natDegree+16) (32*a.natDegree):=f.top
 change B.den.natDegree=8*S.e.natDegree at dz

 have sm:=bound _ (f.witness (f.direct S.U.natDegree le_rfl))
 refine ⟨by rw[←dy];exact sm,?_⟩
 by_cases lo:U.natDegree≤32000
 ·exact .inl lo
 by_cases hi:38000≤U.natDegree
 ·exact .inr (.inl hi)
 by_cases big:4000≤B.den.natDegree
 ·exact .inr (.inr (.inl big))
 let q0:=(71536+2*S.U.natDegree)/5
 have cert:=Frame.uCDd small f (by omega) (by omega) (by omega)
   6000 2 1200 5 q0 (by decide) rfl le_rfl (by omega)
   (by unfold q0;omega) (by decide) (by decide) (by unfold q0;omega) (by decide)
 have v:=bound _ cert
 refine .inr (.inr (.inr ⟨by omega,by omega,by omega,?_⟩))
 unfold m
 unfold q0 at v
 omega
end ProximityPrize.SubmissionBinaryLower.ucG
end
end
