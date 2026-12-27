import ProximityPrize.SubmissionBinaryLower.Global72
import ProximityPrize.SubmissionBinaryLower.Dual67
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "ι" => emb L
variable {I:Type} [Fintype I]
theorem flexible60 {D:I→I→ℝ} {a p r t:I→ℝ} {V c η e res:ℝ}
 (sym:∀i j,D i j=D j i)
 (vr:∀i,potential D r i=a i) (vt:∀i,potential D t i=1)
 (bill:∑i,(3*a i+V+c*p i)*r i≤res)
 (ect:∑i,(3*a i+V+c*p i)*t i≤e)
 (le:c≤6*η)
 (cov:∀u:I→ℝ,0≤η^2+2*η*(∑i,u i*p i)+∑i,u i*(∑j,D i j*u j)):
 3*∑i,r i+V*∑i,t i+c*∑i,t i*p i≤e ∧
 ∀z l:ℝ,6*z*∑i,a i+6*z*η*∑i,p i-res-3*z^2*∑i,∑j,D i j≤
  3*η^2+(6*η-c)*∑i,r i*p i-V*∑i,r i+
   6*l*((∑i,r i)-z*Fintype.card I+η*∑i,t i*p i)+3*l^2*∑i,t i:=by
 have dual:(∑i,a i*t i)=∑i,r i:=by
  simp only[←vr,potential,Finset.sum_mul]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  calc
   _=potential D t j*r j:=by
    simp only[potential,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw[sym i j]; ring
   _=_:=by rw[vt,one_mul]
 constructor
 ·apply le_trans _ ect
  rw[←dual]
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by ring))
 intro z l
 let v:=fun i=>r i+l*t i
 have ve (i:I):potential D v i=a i+l:=by
  calc
   _=potential D r i+l*potential D t i:=by
    simp only[potential,v,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
   _=_:=by rw[vr,vt,mul_one]
 have hit:(∑i,v i*p i)=(∑i,r i*p i)+l*∑i,t i*p i:=by
  simp only[v,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
 have pay:(∑i,(3*(a i+l)+c*p i)*v i) ≤
   res+(6*l-V)*∑i,r i+3*l^2*∑i,t i+c*l*∑i,t i*p i:=by
  rw[show (6*l-V)*∑i,r i=(3*l-V)*∑i,r i+3*l*∑i,a i*t i by rw[dual];ring]
  apply le_trans _ (add_le_add_left (add_le_add_left (add_le_add_left bill _) _) _)
  simp only[Finset.mul_sum,←Finset.sum_add_distrib]
  exact le_of_eq (Finset.sum_congr rfl (fun i _=>by unfold v; ring))
 have h:=tangent v sym ve c _ _ η z hit.le pay le cov
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
 linarith only[h]
namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a p k M:I→ℕ} {w V c:ℕ}
theorem flexPos60 [Infinite L] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
  (pm:∀i,p i≤ M i) (trial:Trial g d P Q p w)
  (ks:∀i,k i=a i+V+c*p i)
  (vert:B.map (evalRingHom 0)≠0∧Seal g B d e P Q a k)
  (η:ℝ) (le:(c:ℝ)≤6*η):
  ∃R T H U:ℝ,0≤R∧0≤T∧0≤H∧0≤U∧H≤R∧H≤w∧U≤T∧U≤1 ∧
   3*R+V*T+c*U≤e ∧
   ∀z l:ℝ,6*z*∑i,(a i:ℝ)+6*z*η*∑i,(p i:ℝ)-
    ((resultant g B d e).rootMultiplicity 0:ℝ)-3*z^2*∑i,∑j,kernel P Q M i j≤
     3*η^2+(6*η-c)*H-V*R+6*l*(R-z*Fintype.card I+η*U)+3*l^2*T:=by
 obtain ⟨m,_⟩:=measure_zero_exists L
 obtain ⟨h,r⟩:=fac_pad m v.gn v.gd
 let R:ℝ:=1+∑i,(M i:ℝ)
 have rp:0< R:=by unfold R;positivity
 have mr (i:I):(M i:ℝ)≤ R:=by
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum (f:=fun i=>(M i:ℝ))
   (fun i _=>by positivity) (Finset.mem_univ _))
 have eq:kernel P Q M =
   fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j):=by
  ext i j;exact (v.depth m pos i j).symm
 have ex (i:I):(a i:ℝ)=m.val h.z+
   ∑j,(Point.paths m).d (v.tag m pos i) (h.points R rp j):=v.exacts m pos h rp mr i
 obtain ⟨β,hβ⟩:=v.chargeExtra m pos vert.2 rp mr vert.1
 obtain ⟨l,ln,lv,lu,lc⟩:=(Point.paths m).projectPlus (F:=Fin e)
  (v.tag m pos) (fun i=>2*(a i:ℝ)+(k i:ℝ)) (fun i=>(a i:ℝ))
  (h.points R rp) (m.val h.z)
  (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
  h.nn ex (v.chargeRoot m pos h r rp mr) (fun _=>⟨β,hβ⟩)
 obtain ⟨t,tn,tv,tu,tc⟩:=(Point.paths m).absorbZeroPlus (v.tag m pos) hβ
 have pu (i:I):(p i:ℝ)≤1:=by
  rcases trial with q|⟨T,_,_,q⟩
  ·simp[q]
  rw[q];split <;>norm_num
 have bd (s:I→ℝ) (sn:∀i,0≤s i):∑i,s i*p i≤∑i,s i:=
  Finset.sum_le_sum (fun i _=>mul_le_of_le_one_right (sn i) (pu i))
 have lh:∑i,l i*p i≤(w:ℝ):=by
  simpa using trial.upper v m pos h rp (u:=0) le_rfl ln (by rw[add_zero];exact lu)
 have th:∑i,t i*p i≤(1:ℝ):=by
  rcases trial with q|⟨T,_,_,eq⟩
  ·simp[q]
  let s:Point m:=⟨⟨ι T,ι 1,richV.pol m _,richV.pol m _,
    Or.inr (normalized m (by simp))⟩,1,one_pos⟩
  apply le_trans _ (tu s)
  apply Finset.sum_le_sum
  intro i _
  rw[mul_comm,eq]
  apply mul_le_mul_of_nonneg_right _ (tn i)
  split
  case isFalse=>simpa using (Point.paths m).nn s (v.tag m pos i)
  rename_i e
  have one:(1:ℝ)≤(M i:ℝ):=by exact_mod_cast pos i
  rw[Nat.cast_one]
  apply (Point.spec _ _ _).mpr
  refine ⟨le_rfl,one,?_⟩
  change richV m (ι T*ι (Q i)-ι 1*ι (P i)) 1
  rw[←map_mul,←map_mul,←map_sub]
  have dvd:X^1∣T*Q i-1*P i:=by
   rw[pow_one,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_mul,one_mul]
   exact sub_eq_zero.mpr e.symm
  simpa using atLeast m dvd
 have cov:=trial.covered v.pq pm η
 rw[eq] at cov ⊢
 refine ⟨∑i,l i,∑i,t i,∑i,l i*p i,∑i,t i*p i,
  Finset.sum_nonneg (fun i _=>ln i),Finset.sum_nonneg (fun i _=>tn i),
  Finset.sum_nonneg (fun i _=>mul_nonneg (ln i) (by positivity)),
  Finset.sum_nonneg (fun i _=>mul_nonneg (tn i) (by positivity)),
  bd l ln,lh,bd t tn,th,?_⟩
 apply flexible60 (D:=fun i j=>(Point.paths m).d (v.tag m pos i) (v.tag m pos j))
  (a:=fun i=>(a i:ℝ)) (p:=fun i=>(p i:ℝ)) (r:=l) (t:=t) (V:=V)
  (fun _ _=>Point.sym _ _) lv tv _ _ le cov
 ·apply le_trans _ (lc.trans _)
  ·apply Finset.sum_le_sum
   intro i _
   rw[ks]
   push_cast
   exact le_of_eq (by ring)
  have eq:=(credit h r v.bd v.rn).2
  rw[Fintype.card_fin] at eq ⊢
  linarith only[eq]
 ·rw[Fintype.card_fin] at tc
  apply le_trans _ tc
  apply Finset.sum_le_sum
  intro i _
  rw[ks]
  push_cast
  exact le_of_eq (by ring)
end Inputs
/-- The two degree-fourteen estimates use the same geometric survey. -/
class Pricing72 where
 useB : Bool

variable [pricing : Pricing72]

def price72 (e:ℕ) : Global72.Rates :=
 if e=13 then Global72.priceD else if e=14 then
   if pricing.useB then Global72.priceB else Global72.priceA
 else Global72.priceLast

def zFlex60 (e:ℕ):ℝ:=if e=13 then 7 else if e=14 then (if pricing.useB then 8 else 429/50) else 222/25
def etaFlex60 (e:ℕ):ℝ:=if e=13 then 49/25 else if e=14 then (if pricing.useB then 13/5 else 376/125) else 161/50
def recovery60 (e:ℕ):ℝ:=if e=13 then 801/100 else if e=14 then (if pricing.useB then 1513999/100000 else 1642277/100000) else 23/2
def unitPrice72 (e:ℕ):ℝ:=if e=13 then 6 else if e=14 then (if pricing.useB then 6 else 13/2) else 9
def grossPeak72 (e:ℕ):ℝ:=if e=14 then 30+(if pricing.useB then 356999/100000 else 210569/50000) else 37

theorem zFlex60_eq72 (e:ℕ) : zFlex60 e = (price72 e).q := by
 unfold zFlex60 price72
 split_ifs <;> first | rfl | omega | norm_num [Global72.priceA, Global72.priceB, Global72.priceD, Global72.priceLast]

theorem etaFlex60_eq72 (e:ℕ) : etaFlex60 e = (price72 e).h := by
 unfold etaFlex60 price72
 split_ifs <;> first | rfl | omega | norm_num [Global72.priceA, Global72.priceB, Global72.priceD, Global72.priceLast]

theorem recovery60_eq72 (e:ℕ) : recovery60 e = (price72 e).recovery := by
 unfold recovery60 price72
 split_ifs <;> first | rfl | omega | norm_num [Global72.priceA, Global72.priceB, Global72.priceD, Global72.priceLast]

theorem unitPrice72_eq72 (e:ℕ) : unitPrice72 e = (price72 e).unit := by
 unfold unitPrice72 price72
 split_ifs <;> first | rfl | omega | norm_num [Global72.priceA, Global72.priceB, Global72.priceD, Global72.priceLast]

theorem grossPeak72_eq72 (e:ℕ) : grossPeak72 e = (price72 e).peak+(price72 e).lead := by
 unfold grossPeak72 price72
 split_ifs <;> first | rfl | omega | norm_num [Global72.priceA, Global72.priceB, Global72.priceD, Global72.priceLast]

theorem unitPrice72_ge (e:ℕ) : 6 ≤ unitPrice72 e := by
 unfold unitPrice72
 split_ifs <;> norm_num

set_option maxHeartbeats 3200000 in
theorem flexBound60 {e g:ℕ} (lo:13≤e) (he:e≤15) (hg:0<g)
 {R T H U S:ℝ} (un:0≤U)
 (hr:H≤R) {F:ℝ} (fnn:0≤F) (hw:H≤3∨2≤g∨14≤F) (ut:U≤T) (uo:U≤1)
 (vol:3*R+2*(g:ℝ)*T+U≤e)
 (bound:∀l:ℝ,S≤2-18*etaFlex60 e+recovery60 e*g+(6*etaFlex60 e-1)*H-2*g*R+
   6*l*(R-zFlex60 e+etaFlex60 e*U)+3*l^2*T):S≤F:=by
 by_cases small:g≤3
 ·rcases show g=1∨g=2∨g=3 by omega with rfl|rfl|rfl
  ·rcases show e=13∨e=14∨e=15 by omega with rfl|rfl|rfl
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (34/25),vol,un,hr,hw,ut,uo,fnn]
    linarith only[bound (1707/1000),vol,un,hr,hw,ut,uo,fnn]
   ·rcases pricing with ⟨_|_⟩
    ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
     rcases hw with hw|hw
     ·linarith only[bound (643/500),vol,un,hr,hw,ut,uo,fnn]
     linarith only[bound (381/200),vol,un,hr,hw,ut,uo,fnn]
    ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
     rcases hw with hw|hw
     ·linarith only[bound (6/5),vol,un,hr,hw,ut,uo,fnn]
     linarith only[bound (1733/1000),vol,un,hr,hw,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound hw
    rcases hw with hw|hw
    ·linarith only[bound (1),vol,un,hr,hw,ut,uo,fnn]
    linarith only[bound (5/3),vol,un,hr,hw,ut,uo,fnn]
  ·rcases show e=13∨e=14∨e=15 by omega with rfl|rfl|rfl
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (2373/1000),vol,un,hr,ut,uo,fnn]
   ·rcases pricing with ⟨_|_⟩
    ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
     linarith only[bound (643/250),vol,un,hr,ut,uo,fnn]
    ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
     linarith only[bound (12/5),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (7/3),vol,un,hr,ut,uo,fnn]
  ·rcases show e=13∨e=14∨e=15 by omega with rfl|rfl|rfl
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (76/25),vol,un,hr,ut,uo,fnn]
   ·rcases pricing with ⟨_|_⟩
    ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
     linarith only[bound (3239/1000),vol,un,hr,ut,uo,fnn]
    ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
     linarith only[bound (3067/1000),vol,un,hr,ut,uo,fnn]
   ·norm_num[zFlex60,etaFlex60,recovery60] at vol bound
    linarith only[bound (3),vol,un,hr,ut,uo,fnn]
 have gg:(4:ℝ)≤g:=by exact_mod_cast (by omega:4≤g)
 have gn:0≤(g:ℝ):=by positivity
 have h:=bound (2*g/3)
 have k:=mul_le_mul_of_nonneg_left ut gn
 have gv:=mul_le_mul_of_nonneg_left vol gn
 interval_cases e <;> rcases pricing with ⟨_|_⟩
 all_goals norm_num[zFlex60,etaFlex60,recovery60] at h vol gv;linarith only[h,hr,vol,k,un,gg,fnn,gv]
def scope60 (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ):ℝ:=
 let z:ℝ:=zFlex60 e/Fintype.card I
 6*z*∑i,(a i:ℝ)+6*z*etaFlex60 e*∑i,(p i:ℝ)+29-3*(etaFlex60 e+3)^2+
 recovery60 e*g-((resultant h B 4 e).rootMultiplicity 0:ℝ)-
 3*z^2*(∑i,∑j,kernel P Q (capW a p g 1) i j)
theorem thick60 [Nonempty I] [Infinite L] {h B:L[X][X]} {e g w:ℕ}
  {P Q:I→ L[X]} {a p:I→ℕ} (r:Repair h B e P Q a p w (2*g) (0+1) 0)
  (hg:0<g) (lo:13≤e) (he:e≤15) {F:ℝ} (fnn:0≤F) (hw:w≤3∨2≤g∨14≤F):scope60 h B e P Q a p g≤F:=by
 have cap (i:I):3*a i+2*g+(0+1)*p i≤capW a p g 1 i:=by unfold capW capV; omega
 have pm (i:I):p i≤capW a p g 1 i:=by unfold capW capV; omega
 have hv:0<2*g:=by omega
 obtain ⟨_,bn⟩:=r.extra hv
 have v:=r.inputs cap
 have hs:Seal h (C (X^0)*B) 4 e P Q a (demand a p (2*g) (0+1)):=by
  intro i
  obtain ⟨A,ad,dv,se,hits⟩:=r.patched i
  exact ⟨A,ad,dv,se hv,fun lt=>False.elim ((not_lt.mpr r.hdeg.ge) lt),hits⟩
 have en:((0+1:ℕ):ℝ)≤6*etaFlex60 e:=by unfold etaFlex60;split_ifs<;>norm_num
 obtain ⟨R,T,H,U,_,_,_,un,hr,hwt,ut,uo,vol,bd⟩:=v.flexPos60 (fun i=>by have:=cap i; omega) pm r.trial
  (c:=0+1) (V:=2*g) (fun _=>rfl) ⟨by simpa using bn,hs⟩ (etaFlex60 e) en
 norm_num at vol
 refine flexBound60 lo he hg un hr fnn (hw.imp_left (fun x=> hwt.trans (by exact_mod_cast x))) ut uo vol ?_
 intro l
 have b:=bd (zFlex60 e/Fintype.card I) l
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 rw[div_mul_cancel₀ _ n] at b
 rw[pow_zero,map_one,one_mul] at b
 norm_num at b
 unfold scope60
 linarith only[b]
theorem regular60 [Nonempty I] [Infinite L] {h B:L[X][X]} {e g u:ℕ}
  {P Q:I→ L[X]} {a p:I→ℕ} (r:Repair h B e P Q a p 3 (2*g) (u+1) u)
  (hu:u≤1) (lo:13≤e) (he:e≤15):scope60 h B e P Q a p g≤0:=by
 have cap (i:I):3*a i+2*g+(u+1)*p i≤capW a p g 1 i:=by
  unfold capW capV
  have:=Nat.mul_le_mul_right (p i) (show u+1≤2 by omega)
  omega
 have pm (i:I):p i≤capW a p g 1 i:=by unfold capW capV; omega
 rcases Nat.eq_zero_or_pos g with rfl|hg
 ·have rate:=r.tariff cap pm (etaFlex60 e) (zFlex60 e/Fintype.card I)
    (by push_cast;unfold etaFlex60;split_ifs<;>linarith only[show (u:ℝ)≤1 by exact_mod_cast hu])
  unfold scope60
  interval_cases e<;>rcases pricing with ⟨_|_⟩<;>norm_num[etaFlex60] at rate ⊢<;>linarith only[rate,show (u:ℝ)≤1 by exact_mod_cast hu]
 have eq: u=0:=(r.extra (by omega)).1
 subst u
 exact thick60 r hg lo he le_rfl (.inl le_rfl)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b:ℕ}
variable [pricing : Pricing72]
theorem hueScope60 [Infinite L] [Nonempty I] (v:Wall h B e P Q a)
  (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
  (fixed:quotaV h B e P Q a)
  (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (hi:c≤3*d+1)
  (trial:Trial H 4 P Q p w) (u:Cluster P Q p b)
  (η ζ z:ℝ) (qz:z=zFlex60 e) (hz:η=etaFlex60 e)
  (le:(c:ℝ)≤6*η+6*ζ)
  (exceed:(6*ζ≤(c:ℝ))∨∀i,p i=0→ shade a d i=0):
  scope60 h B e P Q a p 0≤6*z*(d-ζ)-(d:ℝ)*e +
   29-3*(η+3)^2+3*((η+ζ)^2+(b:ℝ)*ζ^2)-((c:ℝ)-6*η-6*ζ)*w:=by
 obtain ⟨_,eq,rc⟩:=v.reduce fac
 have pm (i:I):0< capW a p 0 1 i:=by unfold capW capV;have:=eq i;omega
 have zf:=(hueWall (p:=p) v fac pr fixed unit lo hi).hue51 (c:=c)
  pm trial u (fun _=>rfl) η ζ (z/Fintype.card I) le exceed
 have n:(Fintype.card I:ℝ)≠0:=by positivity
 have ss:(∑i,(a i:ℝ))=∑i,((shade a d i:ℝ)+(d:ℝ)):=by
  apply Finset.sum_congr rfl
  intro i _
  exact_mod_cast eq i
 rw[Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
 subst η
 subst z
 unfold scope60
 simp only[ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
 have x:=div_mul_cancel₀ (zFlex60 e) n
 linarith only[zf,congrArg (fun t:ℝ=>t*d) x,congrArg (fun t:ℝ=>t*ζ) x]
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
  {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
  {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ}
def tag60 (e:ℕ):ℝ:=max ((13:ℝ)-(e:ℝ)) 0
theorem tag60nn (top:e≤15):0≤tag60 e:=by
 exact le_max_right _ _
variable [pricing : Pricing72]
def debt60 (e d:ℕ) (peak deep:Prop):ℝ:=
 if d=0 then 3*unitPrice72 e else if d=1 then (if peak then grossPeak72 e else 3*unitPrice72 e)
 else if deep then 3*unitPrice72 e*d
 else if d=2 then 3*unitPrice72 e else unitPrice72 e*(3*(d:ℝ)-4)

end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
