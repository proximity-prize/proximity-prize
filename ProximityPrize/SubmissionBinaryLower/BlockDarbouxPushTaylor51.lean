import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushResidues51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushTrial51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushInf51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxMotionYield51
import ProximityPrize.SubmissionBinaryLower.GroupOfWeightedResultant
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushVal51
set_option autoImplicit false
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6407Prefix.Jet49
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => Ext L
local notation "ι" => emb L
variable {I:Type} {P Q:I→ L[X]} {a p:I→ℕ}
structure Paint (P Q:I→ L[X]) (p:I→ℕ) (H:L[X][X]) (x:L) (d:ℕ) where
  y:I→ L
  f:L[X]
  n:f≠0
  b:f.natDegree≤5
  c:(X-C x)^3∣f
  v:d=1→ f.derivative=H.map (evalRingHom 0)
  t:d≠1→ f.derivative=0
  pt: ∀i,(P i).eval 0=y i*(Q i).eval 0∧(Q i).eval 0≠0∧f.eval (y i)=0
  hit: ∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0
namespace Paint
variable {H B:L[X][X]} {x:L} {d e:ℕ} (u:Paint P Q p H x d)
theorem agree (i:I):p i=if u.y i=x then 1 else 0:=by
  rw [u.hit,(u.pt i).1,mul_left_inj' (u.pt i).2.1]

theorem same (i j:I):u.y i=u.y j↔(P i*Q j-Q i*P j).eval 0=0:=by
  rw [eval_sub,eval_mul,eval_mul,sub_eq_zero,(u.pt i).1,(u.pt j).1,mul_assoc,
     mul_left_comm ((Q i).eval 0),mul_left_inj' (mul_ne_zero (u.pt i).2.1 (u.pt j).2.1)]
theorem unique (fd:u.f.derivative=0) (i:I):u.y i=x:=by
  obtain ⟨g,e₁⟩:=u.c
  have e:g.eval x=0:=by
    let l:=X-C x
    have ne:l^2≠0:=pow_ne_zero _ (X_sub_C_ne_zero _)
    have h:l^2*(g+l*g.derivative)=0:=by
      rw [e₁,show (X-C x)^3=l^2*l by unfold l;ring,
        mul_assoc,derivative_mul,B6407ExteriorHasse.derivative_square,derivative_mul] at fd
      simpa [l] using fd
    have g1:=(mul_eq_zero.mp h).resolve_left ne
    simpa [l] using congrArg (fun q:L[X]=>q.eval x) g1
  by_contra neq
  have dx:(X-C x)^4 ∣ u.f:=by
    rw [e₁,show (4:ℕ)=3+1 by decide,pow_add,pow_one]
    exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr e)
  have dy:=multi2 _ _ (u.pt i).2.2 (by rw [fd,eval_zero])
  have cp:IsCoprime (X-C x) (X-C (u.y i)):=(irreducible_X_sub_C x).coprime_iff_not_dvd.mpr
      (fun h=>Ne.symm neq (by simpa [IsRoot,sub_eq_zero] using dvd_iff_isRoot.mp h))
  have mn:=natDegree_le_of_dvd (cp.pow.mul_dvd dx dy) u.n
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)),
      natDegree_pow,natDegree_pow,natDegree_X_sub_C,natDegree_X_sub_C] at mn
  have:=u.b;omega
theorem nonscalar (fd:d=1) (v:Wall H B e P Q a) (i:I) (nz:u.f.derivative.eval (u.y i)≠0):
    a i=0:=by
  rw [v.eq]
  apply rootMultiplicity_eq_zero
  have q:(Q i).eval 0≠0:=(u.pt i).2.1
  change (form H 4 (P i) (Q i)).eval 0≠0
  rw [u.v fd] at nz
  rw [←coe_evalRingHom,form_map,coe_evalRingHom,form_eval _ _ _ _ q (natDegree_map_le.trans v.hd.le),
    (u.pt i).1,mul_div_cancel_right₀ _ q]
  exact mul_ne_zero (pow_ne_zero _ q) nz

include u
theorem classes (v:Wall H B e P Q a):
    (d=1∧(Nonempty (Cluster P Q p 1)∨(Nonempty (Cluster P Q p 2) ∧ ∀i,p i=0→ a i=0))) ∨
    (d≠1∧Nonempty (Cluster P Q p 0) ∧ ∀i,p i=1):=by
  by_cases fd:d=1
  case neg=>
    have root:=u.unique (u.t fd)
    exact Or.inr ⟨fd,⟨⟨u.y,{x},x,by simp,by simp,by simp [root],u.agree,u.same⟩⟩,
      by simp [u.agree,root]⟩
  left
  refine ⟨fd,?_⟩
  rcases boundResidues u.f x u.n u.b u.c with ⟨y,h⟩|⟨⟨s,hs,n,sf⟩,raw⟩
  · have card:({x,y}:Finset L).card≤1+1:=by
      have:=Finset.card_insert_le x ({y}:Finset L)
      simpa using this
    left
    refine ⟨⟨u.y,{x,y},x,by simp,card,?_,u.agree,u.same⟩⟩
    exact fun i=>by simpa using h _ (u.pt i).2.2
  right
  refine ⟨⟨⟨u.y,s,x,hs,n,fun i=>sf _ (u.pt i).2.2,u.agree,u.same⟩⟩,?_⟩
  intro i hi
  rw [u.agree] at hi
  exact u.nonscalar fd v i (raw _ (u.pt i).2.2 (by simpa using hi))
end Paint
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4600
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
variable {I:Type} {P Q:I→ L[X]} {a p:I→ℕ}
variable {h H:L[X][X]} {A B D:L[X]} {w d:ℕ} {x:L}

theorem walk51 (src:h=C A*X^4+C B*X^2+C D) (u v:L[X]):
    h.eval (u+v)=h.eval u+(A*v^4+B*v^2):=by
  simp only [src,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  have ep:(u+v)^4=u^4+v^4:=by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,add_pow_char _ _ 2,add_pow_char _ _ 2,pow_mul,pow_mul]
  rw [ep,add_pow_char _ _ 2];ring

theorem slope3 (src:h=C A*X^4+C B*X^2+C D)
    (thin:X^2∣B→¬X^4∣h.eval (C x)):
    ∃T:L[X],T.eval 0=x ∧ ¬X^4∣h.eval T:=by
  by_cases bad:X^4∣h.eval (C x)
  case neg=>exact ⟨C x,eval_C,bad⟩
  refine ⟨C x+X,by simp,fun dvd=>thin ?_ bad⟩
  rw [walk51 src] at dvd
  have q:(X:L[X])^4∣B*X^2:=by
    exact (dvd_add_right (dvd_mul_of_dvd_right (dvd_refl _) A)).mp ((dvd_add_right bad).mp dvd)
  rw [show (4:ℕ)=2+2 by decide,pow_add] at q
  exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp q

theorem split51 (src:h=C A*X^4+C B*X^2+C D) (fac:h=C (X^d)*H):
    H=C (H.coeff 4)*X^4+C (H.coeff 2)*X^2+C (H.coeff 0):=by
  apply mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero d (X_ne_zero (R:=L))))
  have e(j:ℕ):(X:L[X])^d*H.coeff j=(C A*X^4+C B*X^2+C D).coeff j:=by
    rw [←coeff_C_mul,←fac,src]
  rw [←fac,src,mul_add,mul_add,←mul_assoc,←mul_assoc (C (X^d)) (C (H.coeff 2)),
    ←map_mul,←map_mul,←map_mul,e,e,e]
  simp [coeff_C_mul,coeff_X_pow,coeff_C]

theorem slope4 [Infinite L] (src:h=C A*X^4+C B*X^2+C D)
    (pr:h.map (evalRingHom 0)≠0) (x:L):
    ∃T:L[X],T.eval 0=x ∧ ¬X^5∣h.eval T:=by
  by_contra! no
  have base:=no (C x) (by simp)
  have tilt (s:L):X^5∣A*(C s*X)^4+B*(C s*X)^2:=by
    have q:=no (C x+C s*X) (by simp)
    rw [walk51 src] at q
    exact (dvd_add_right base).mp q
  have one:X^5∣A*X^4+B*X^2:=by simpa using tilt 1
  obtain ⟨s,hs⟩:=Infinite.exists_notMem_finset ({0,1}:Finset L)
  simp at hs
  have n:s^4-s^2≠0:=by
    rw [show s^4-s^2=s^2*(s-1)^2 by linear_combination CharTwo.two_eq_zero (R:=L)*(s^3-s^2)]
    exact mul_ne_zero (pow_ne_zero _ hs.1) (pow_ne_zero _ (sub_ne_zero.mpr hs.2))
  have a5:X^5∣(A*C (s^4-s^2))*X^4:=by
    have d:=dvd_sub (tilt s) (dvd_mul_of_dvd_right one ((C s)^2))
    rwa [show A*(C s*X)^4+B*(C s*X)^2-C s^2*(A*X^4+B*X^2)=
      (A*C (s^4-s^2))*X^4 by rw [map_sub,map_pow,map_pow];ring] at d
  rw [show (5:ℕ)=1+4 by decide,pow_add,pow_one] at a5
  have an:=(mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp a5
  rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_mul,eval_C] at an
  have a0:=(mul_eq_zero.mp an).resolve_right n
  have b3:X^3∣A*X^2+B:=by
    rw [show (5:ℕ)=3+2 by decide,pow_add,show A*X^4+B*X^2=(A*X^2+B)*X^2 by ring] at one
    exact (mul_dvd_mul_iff_right (pow_ne_zero _ X_ne_zero)).mp one
  have b0:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(3:ℕ)≠0)).trans
    (by simpa using b3:(X-C 0)^3∣A*X^2+B))
  simp [IsRoot] at b0
  have c0:=dvd_iff_isRoot.mp ((dvd_pow_self _ (by decide:(5:ℕ)≠0)).trans
    (by simpa using base:(X-C 0)^5∣h.eval (C x)))
  simp [IsRoot,src,a0,b0] at c0
  apply pr
  simp [src,a0,b0,c0]

theorem makeTrial (hd:h.natDegree=4)
    (pm:∀i,p i=if (P i).eval 0=x*(Q i).eval 0 then 1 else 0)
    (input:∃T:L[X],T.eval 0=x ∧ ¬X^(w+1)∣h.eval T):Trial h 4 P Q p w:=by
  obtain ⟨T,T₀,he⟩:=input
  have hn:h.eval T≠0:=by intro hz;exact he (hz ▸ dvd_zero _)
  have hc:(h.eval T).rootMultiplicity 0≤ w:=by
    by_contra! h
    apply he
    simpa using (le_rootMultiplicity_iff (a:=(0:L)) hn).mp h
  exact Or.inr ⟨T,by rwa [form_one _ _ _ hd.le],by rwa [form_one _ _ _ hd.le],
    fun i=>by rw [T₀,pm]⟩
end
section
variable {I:Type} [Fintype I] {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
    {a p k M:I→ℕ} {w c u b:ℕ}

def scope (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a p:I→ℕ) (g:ℕ) (z:ℝ):ℝ:=
  let n:ℝ:=Fintype.card I
  let η:=z*141/200-3
  6*(z/n)*(∑i,(a i:ℝ))+
  6*(z/n)*η*(∑i,(p i:ℝ))+(29-3*(z*141/200)^2)+
  (38/3+4*z*(1-141/200)-2*(e:ℝ)/3)*(g:ℝ)-
  ((resultant h B 4 e).rootMultiplicity 0:ℝ)-
  3*(z/n)^2*(∑i,∑j,kernel P Q (capW a p g 1) i j)

def quotaV (h B:L[X][X]) (e:ℕ) (P Q:I→ L[X]) (a:I→ℕ):Prop:=
  ∀x:L,∃A:L[X][X],(B+h*A).natDegree≤ e ∧
     ∀i,(P i).eval 0=x*(Q i).eval 0→ X^(3*a i+1)∣form (B+h*A) e (P i) (Q i)
theorem hueWall (v:Wall h B e P Q a)
    (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
    (fixed:quotaV h B e P Q a)
    (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (hi:c≤3*d+1):
    Inputs H B 4 e P Q (shade a d) (fun i=>shade a d i+c) (capW a p 0 1):=by
  obtain ⟨v',eq,_⟩:=v.reduce fac
  refine ⟨v'.hd.le,v'.hn,v'.bd,v'.rn,Or.inl pr,v'.qn,v'.pq,v'.fn,v'.eq,?_,?_⟩
  · intro i
    unfold capW capV
    have:=eq i
    omega
  intro i
  let y:=(P i).eval 0/(Q i).eval 0
  obtain ⟨A,deg,pay⟩:=fixed y
  refine ⟨_,deg,by rw [add_sub_cancel_left,fac];exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _,
    fun lt=>False.elim ((not_lt.mpr v'.hd.ge) lt),?_⟩
  intro j meet
  have act:(P j).eval 0=y*(Q j).eval 0:=by
    unfold y
    rw [eval_sub,eval_mul,eval_mul,sub_eq_zero] at meet
    rw [div_mul_eq_mul_div,meet,mul_div_cancel_left₀ _ (unit i)]
  apply dvd_trans _ (pay j act)
  apply pow_dvd_pow
  have:=eq j
  dsimp only
  omega
theorem hueScope [Infinite L] [Nonempty I] (v:Wall h B e P Q a)
    (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
    (fixed:quotaV h B e P Q a)
    (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (hi:c≤3*d+1)
    (trial:Trial H 4 P Q p w) (u:Cluster P Q p b)
    (η ζ z:ℝ) (hz:η=z*141/200-3)
    (le:(c:ℝ)≤6*η+6*ζ)
    (exceed:(6*ζ≤(c:ℝ)) ∨ ∀i,p i=0→ shade a d i=0):
    scope h B e P Q a p 0 z≤6*z*(d-ζ) - (d:ℝ)*e +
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
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ss
  subst η
  unfold scope
  simp only [ss,rc,Nat.cast_add,Nat.cast_mul,Nat.cast_zero]
  have x:=div_mul_cancel₀ z n
  linarith only [zf,congrArg (fun t:ℝ=>t*d) x,congrArg (fun t:ℝ=>t*ζ) x]
end
section
variable {I:Type} [Fintype I] [Nonempty I] [Infinite L]
    {h H B:L[X][X]} {e d:ℕ} {P Q:I→ L[X]}
    {a p k M:I→ℕ} {w c u b g:ℕ} {z:ℝ}

theorem repaired (r:Repair h B e P Q a p w (2*g) c u)
    (hc:c≤2) (hz:z=13/2∨z=7):
    scope h B e P Q a p g z ≤
      29-3*(z*141/200)^2+3*(z*141/200-3)^2-
      ((c:ℝ)-6*(z*141/200-3))*w+4*u+(2-2*(c:ℝ))/3*g:=by
  have cap (i:I):3*a i+2*g+c*p i≤ capW a p g 1 i:=by
    unfold capW capV
    have:=Nat.mul_le_mul_right (p i) hc
    omega
  have pm (i:I):p i≤ capW a p g 1 i:=by unfold capW capV;omega
  have v:=r.tariff cap pm (z*141/200-3) (z/Fintype.card I)
    (by rcases hz with rfl|rfl <;> linarith only [show (c:ℝ)≤2 by exact_mod_cast hc])
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
  push_cast at v
  unfold scope
  have n:(Fintype.card I:ℝ)≠0:=by positivity
  linarith only [v,congrArg (fun t:ℝ=>t*g) (div_mul_cancel₀ z n)]
def debt (d:ℕ):ℝ:=if d=0 then 16 else if d=1 then 28 else if d=2 then 48 else 48*(d:ℝ)-64

theorem plainScope (r:Repair h B e P Q a p 3 (2*g) (u+1) u)
    (hu:u≤1) (hz:z=13/2∨z=7):
    scope h B e P Q a p g z≤0:=by
  refine (repaired r (by omega) hz).trans ?_
  rcases show u=0∨u=1 by omega with rfl|rfl <;> norm_num <;>
    linarith only [Nat.cast_nonneg (α:=ℝ) g]

theorem plainFour (r:Repair h B e P Q a p (4+d) (2*g) c 0)
    (hu:c≤1) (sg:c=0→ g≤1∧d=0) (hz:z=13/2∨z=7):
    scope h B e P Q a p g z≤ debt d:=by
  refine (repaired r (by omega) hz).trans ?_
  rcases show c=0∨c=1 by omega with rfl|rfl
  · obtain ⟨le,rfl⟩:=sg rfl
    rcases hz with rfl|rfl <;> norm_num [debt] <;> linarith only [show (g:ℝ)≤1 by exact_mod_cast le]
  · unfold debt
    rcases hz with rfl|rfl <;> push_cast <;> split_ifs <;> try subst d
    all_goals norm_num <;> linarith only [show (3:ℝ)≤(d:ℝ) by exact_mod_cast show 3≤ d by omega]
theorem paintThree {x:L}
    (v:Wall h B e P Q a)
    (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
    (fixed:quotaV h B e P Q a)
    (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13≤ e)
    (trial:Trial H 4 P Q p w) (ww:w+d=3)
    (paint:Paint P Q p H x d) (hz:z=13/2∨z=7):
    scope h B e P Q a p 0 z≤2:=by
  obtain ⟨v',eq,_⟩:=v.reduce fac
  have he':(13:ℝ)≤ e:=by exact_mod_cast he
  rcases paint.classes v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
  · have ew:w=2:=by omega
    refine (hueScope (c:=4) v fac pr fixed unit lo le_rfl trial u.some _ (2/3) z rfl
        (by rcases hz with rfl|rfl <;> norm_num) (Or.inl (by norm_num))).trans ?_
    rcases hz with rfl|rfl <;> norm_num [ew] <;> linarith
  · have ew:w=2:=by omega
    refine (hueScope (c:=4) v fac pr fixed unit lo le_rfl trial u _ 1 z rfl
        (by rcases hz with rfl|rfl <;> norm_num) (Or.inr s)).trans ?_
    rcases hz with rfl|rfl <;> norm_num [ew] <;> linarith
  · refine (hueScope (c:=7) v fac pr fixed unit lo (by omega) trial u _ 4 z rfl
        (by rcases hz with rfl|rfl <;> norm_num) (Or.inr fun i h=>by rw [s] at h;omega)).trans ?_
    rcases show d=2∨d=3 by omega with rfl|rfl <;> rcases hz with rfl|rfl
    all_goals first
      | rw [show w=1 by omega];norm_num;linarith
      | rw [show w=0 by omega];norm_num;linarith
theorem paintFour {x:L}
    (v:Wall h B e P Q a)
    (fac:h=C (X^d)*H) (pr:H.map (evalRingHom 0)≠0)
    (fixed:quotaV h B e P Q a)
    (unit:∀i,(Q i).eval 0≠0) (lo:0< d) (he:13≤ e)
    (trial:Trial H 4 P Q p 4)
    (paint:Paint P Q p H x d) (hz:z=13/2∨z=7):
    scope h B e P Q a p 0 z≤2+debt d:=by
  obtain ⟨v',eq,_⟩:=v.reduce fac
  have he':(13:ℝ)≤ e:=by exact_mod_cast he
  rcases paint.classes v' with ⟨rfl,⟨u⟩|⟨⟨u⟩,s⟩⟩|⟨ne,⟨u⟩,s⟩
  · refine (hueScope (c:=4) v fac pr fixed unit lo le_rfl trial u.some _ (2/3) z rfl
        (by rcases hz with rfl|rfl <;> norm_num) (Or.inl (by norm_num))).trans ?_
    rcases hz with rfl|rfl <;> norm_num [debt] <;> linarith
  · refine (hueScope (c:=4) v fac pr fixed unit lo le_rfl trial u _ 1 z rfl
        (by rcases hz with rfl|rfl <;> norm_num) (Or.inr s)).trans ?_
    rcases hz with rfl|rfl <;> norm_num [debt] <;> linarith
  · refine (hueScope (c:=7) v fac pr fixed unit lo (by omega) trial u _ 1 z rfl
        (by rcases hz with rfl|rfl <;> norm_num) (Or.inr fun i h=>by rw [s] at h;omega)).trans ?_
    have de:13*(d:ℝ)≤ d*e:=mul_le_mul_of_nonneg_right he' (Nat.cast_nonneg d) |>.trans_eq (mul_comm ..)
    by_cases dd:d=2
    · subst d
      rcases hz with rfl|rfl <;> norm_num [debt] <;> linarith
    have d3:(3:ℝ)≤ d:=by exact_mod_cast show 3≤ d by omega
    rcases hz with rfl|rfl <;> norm_num [debt,ne,dd,lo.ne'] <;> linarith
end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 320000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial
open B6401ContactKerD B6407Prefix Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2] {I:Type}
section
variable {K:Type} [Field K] {g B:K[X][X]} {d e:ℕ}

theorem sylv_zero (gd:g.natDegree≤ d) (bd:B.natDegree≤ e)
    (z:resultant g B d e=0):
    ∃p q:K[X][X],p.degree< d∧q.degree< e∧g*q+B*p=0∧(p=0→ q≠0):=by
   have r:=(Matrix.exists_mulVec_eq_zero_iff (M:=sylvester g B d e)).mpr z
   obtain ⟨v,vn,ve⟩:=r
   let b:=((degreeLT.basis K[X] d).prod (degreeLT.basis K[X] e)).reindex finSumFinEquiv
   let c:=degreeLT.basis K[X] (d+e)
   obtain ⟨u,rfl⟩:=b.equivFun.surjective v
   have l:=LinearMap.toMatrix_mulVec_repr b c (sylvesterMap g B gd bd) u
   change (LinearMap.toMatrix b c _).mulVec (b.equivFun u)=c.equivFun _ at l
   dsimp [b,c] at l
   dsimp [b] at ve
   rw [toMatrix_sylvesterMap',ve] at l
   have zz:sylvesterMap g B gd bd u=0:=c.equivFun.injective (by rw [map_zero];exact l.symm)
   refine ⟨u.1.1,u.2.1,mem_degreeLT.mp u.1.2,mem_degreeLT.mp u.2.2,?_,?_⟩
   · exact congrArg Subtype.val zz
   intro a b'
   have h:u=0:=Prod.ext (Subtype.ext a) (Subtype.ext b')
   exact vn (by rw [h,map_zero])

theorem res_rel (gn:g≠0) (gd:g.natDegree≤ d) (bd:B.natDegree≤ e)
    (top:g.natDegree=d∨B.natDegree=e∧B≠0) (cp:IsRelPrime B g):
    resultant g B d e≠0:=by
   intro z
   obtain ⟨p,q,pd,qd,h,nz⟩:=sylv_zero gd bd z
   have p0:p=0:=by
     rcases top with a|⟨a,b⟩
     · by_contra pn
       have t:g∣p:=cp.symm.dvd_of_dvd_mul_left ⟨-q,by linear_combination h⟩
       have m:=natDegree_le_of_dvd t pn
       have n:=(natDegree_lt_iff_degree_lt pn).mpr pd
       omega
     have q0:q=0:=by
       by_contra qn
       have t:B∣q:=cp.dvd_of_dvd_mul_left ⟨-p,by linear_combination h⟩
       have m:=natDegree_le_of_dvd t qn
       have n:=(natDegree_lt_iff_degree_lt qn).mpr qd
       omega
     rw [q0,mul_zero,zero_add] at h
     exact (mul_eq_zero.mp h).resolve_left b
   rw [p0,mul_zero,add_zero] at h
   exact nz p0 ((mul_eq_zero.mp h).resolve_left gn)
#print axioms res_rel

end
section
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]}
omit [CharP L 2] in
theorem prim_rel (cp:IsRelPrime B g) (x:L):
    (g.map μ).map (evalRingHom x)≠0∨(B.map μ).map (evalRingHom x)≠0:=by
   by_contra! h
   have div (q:K[X][X]) (z:(q.map μ).map (evalRingHom x)=0):C (minpoly K x)∣q:=by
     apply (C_dvd_iff_dvd_coeff _ _).mpr
     intro i
     apply minpoly.dvd
     have a:=congrArg (·.coeff i) z
     rw [coeff_map,coeff_map,coe_evalRingHom,coeff_zero] at a
     change ((q.coeff i).map ι).eval x=0 at a
     rw [eval_map] at a
     rw [aeval_def];exact a
   have u:=isUnit_C.mp (cp (div B h.2) (div g h.1))
   letI:Algebra.IsIntegral K L:=Algebra.IsAlgebraic.isIntegral
   exact (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R:=K) x)).ne' (natDegree_eq_zero_of_isUnit u)

omit [CharP L 2] [Algebra.IsAlgebraic K L] in
theorem res_lift (gn:g≠0) (cp:IsRelPrime B g)
    {d e:ℕ} (gd:(g.map μ).natDegree≤ d) (bd:(B.map μ).natDegree≤ e)
    (top:(g.map μ).natDegree=d∨(B.map μ).natDegree=e∧B.map μ≠0):
    resultant (g.map μ) (B.map μ) d e≠0:=by
   have mi:Function.Injective μ:=Polynomial.map_injective ι (ι).injective
   rw [resultant_map_map]
   apply (_root_.map_ne_zero_iff μ mi).mpr
   rw [natDegree_map_eq_of_injective mi] at gd bd
   apply res_rel gn gd bd _ cp
   rw [natDegree_map_eq_of_injective mi,natDegree_map_eq_of_injective mi] at top
   exact top.imp_right fun h=>⟨h.1,fun e=>h.2 (by rw [e,Polynomial.map_zero])⟩
#print axioms prim_rel
#print axioms res_lift

end
section
local notation "F" => FractionRing L[X]
local notation "ψ" => algebraMap L[X] F
local notation "V("y")" => eval₂RingHom ψ y
variable {K:Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L]
local notation "ι" => algebraMap K L
local notation "μ" => mapRingHom ι
variable {g B:K[X][X]} {w t:ℕ} {P Q:I→ L[X]}

omit [CharP L 2] in
theorem Tier.assemble (a:Tier w t (g.map μ) (B.map μ)) (gn:g≠0) (cp:IsRelPrime B (g^2))
    (qn:∀i,Q i≠0) (pq:∀i,IsCoprime (P i) (Q i))
    (pd:∀i,(P i).natDegree≤ w+(Q i).natDegree)
    (an:∀i,V(ψ (P i)/ψ (Q i)) (g.map μ)≠0)
    (sep:Function.Injective (fun i=>ψ (P i)/ψ (Q i))):
    Sheet w a.G a.J a.d a.e (g.map μ) (B.map μ) P Q:=by
   have r:IsRelPrime B g:=cp.of_dvd_right (dvd_pow_self _ (by decide))
   have n:g.map μ≠0:=fun z=>gn (Polynomial.map_injective μ (Polynomial.map_injective ι (ι).injective) (by rwa [Polynomial.map_zero]))
   exact ⟨a.gd,a.lead,n,a.bd,a.gc,a.bc,a.reach,res_lift gn r a.gd a.bd a.top,
     prim_rel r,qn,fun i=>pair_good (pq i),pd,fun i=>form_nz (qn i) a.gd (an i),
     fun i j ne=>pair_nz (qn i) (qn j) (fun e=>ne (sep e))⟩
#print axioms Tier.assemble

end
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

theorem frmRat (p:BiPoly L) (n:ℕ) (pn:p.natDegree≤ n) (hn:Q≠0) (ye:φ Q*y=φ P):
    φ (form p n P Q)=φ Q^n*V(y) p:=by
  have q:φ Q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr hn
  rw [form_map,form_eval _ _ _ _ q ((natDegree_map_le).trans pn),←ye,mul_div_cancel_left₀ _ q,eval_map]
  rfl

include N in
theorem clear14 (hd:h.natDegree≤4) (fd:f.natDegree≤5)
    (hn:Q≠0) (ye:φ Q*y=φ P) (slope:V(y) h*d.d1 y=V(y) f):
    ∃A:L[X],φ Q^14*(V(y) h^3*d.d2 y)=φ A:=by
  let H:=form h 4 P Q
  let F:=form f 5 P Q
  refine ⟨H^2*(H*(Q*hasseDeriv 2 P+hasseDeriv 2 Q*P)+hasseDeriv 1 Q*F),?_⟩
  have der:=congrArg d.d2 ye
  rw [d.m2,N.map2,N.map1,N.map2] at der
  dsimp only [H,F]
  rw [map_mul,map_pow,map_add,map_mul,map_add,map_mul,map_mul,map_mul,frmRat h 4 hd hn ye,
    frmRat f 5 fd hn ye,←ye,←slope,←der]
  linear_combination -(φ Q^12*V(y) h^2*(V(y) h*φ (hasseDeriv 2 Q)*φ Q*y+φ (hasseDeriv 1 Q)*φ Q*V(y) h*d.d1 y))*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 510000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}

include N in
theorem basePay (hd:h.natDegree≤4) (fd:f.natDegree≤5) (gd:g.natDegree≤ m)
    (bd:B.natDegree≤ e) (room:2*m+14≤ e)
    (hn:Q≠0) (ye:φ Q*y=φ P) (slope:V(y) h*d.d1 y=V(y) f)
    (recov:V(y) B=V(y) g^2*(V(y) h^3*d.d2 y)) (ag:X^a∣form g m P Q):
    X^(2*a)∣form B e P Q:=by
  obtain ⟨A,u⟩:=clear14 N hd fd hn ye slope
  have act:(form g m P Q)^2∣form B e P Q:=by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le room
    refine ⟨A*Q^j,IsFractionRing.injective _ E ?_⟩
    rw [frmRat B _ bd hn ye,map_mul,map_pow,map_mul,map_pow,frmRat g _ gd hn ye,recov,←u]
    rw [pow_add,pow_add,pow_mul]
    ring
  rw [mul_comm 2,pow_mul]
  exact dvd_trans (pow_dvd_pow_of_dvd ag 2) act

theorem hpoly {P:L[X]} {i:ℕ} (dv:X^i∣P):high i (φ P):=by
  obtain ⟨p,rfl⟩:=dv
  exact ⟨p,1,by simp,by simp⟩
theorem unpoly {P:L[X]} {i:ℕ} (u:high i (φ P)):X^i∣P:=by
  obtain ⟨a,b,bn,e⟩:=u
  rw [←map_mul] at e
  have c:IsCoprime X b:=irreducible_X.coprime_iff_not_dvd.mpr (by rw [X_dvd_iff,coeff_zero_eq_eval_zero];exact bn)
  exact c.pow_left.dvd_of_dvd_mul_left ⟨a,IsFractionRing.injective _ _ e⟩
theorem divreg {y:FractionRing L[X]} (rn:Q.eval 0≠0) {i:ℕ} (hy:high i (φ Q*y)):
    high i y:=by
  obtain ⟨a,b,bn,e⟩:=hy
  exact ⟨a,b*Q,by rw [eval_mul];exact mul_ne_zero bn rn,by rw [map_mul,mul_assoc,e]⟩

include N in
theorem regular12 (hy:high 0 y):high 0 (d.d1 y)∧high 0 (d.d2 y):=by
  have orig:=hy
  obtain ⟨p,q,qn,eq⟩:=hy
  rw [pow_zero,one_mul] at eq
  have a:=congrArg d.d1 eq
  have b:=congrArg d.d2 eq
  rw [d.m1,N.map1,N.map1] at a
  rw [d.m2,N.map2,N.map1,N.map2] at b
  have h1:high 0 (d.d1 y):=by
    apply divreg qn
    have r:φ q*d.d1 y=φ (hasseDeriv 1 p)+φ (hasseDeriv 1 q)*y:=by
      rw [←a]
      linear_combination -(φ (hasseDeriv 1 q)*y)*CharTwo.two_eq_zero (R:=E)
    rw [r]
    have h0:=high.mul (high.basic (hasseDeriv 1 q)) orig
    exact high.add (high.basic (hasseDeriv 1 p)) h0
  refine ⟨h1,divreg qn ?_⟩
  have r:φ q*d.d2 y=φ (hasseDeriv 2 p)+(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y):=by
    rw [←b]
    linear_combination -(φ (hasseDeriv 2 q)*y+φ (hasseDeriv 1 q)*d.d1 y)*CharTwo.two_eq_zero (R:=E)
  rw [r]
  have r1:=high.mul (high.basic (hasseDeriv 2 q)) orig
  have r2:=high.mul (high.basic (hasseDeriv 1 q)) h1
  exact high.add (high.basic (hasseDeriv 2 p)) (high.add r1 r2)

end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.Darboux51.Push
open Polynomial B6401ContactKerD FifthJet Sections51 Sections51.Grove
open scoped Classical BigOperators
local notation (priority:=high) "X" => Polynomial.X
variable {L:Type} [Field L] [CharP L 2]
local notation "E" => FractionRing L[X]
local notation "φ" => algebraMap L[X] E
local notation "V("y")" => eval₂RingHom φ y
variable {d:Hasse (FractionRing L[X])} (N:Native (F:=L) d)
variable {h f A B g:BiPoly L} {P Q:L[X]} {a m e:ℕ} {y:FractionRing L[X]}
include N in
theorem markTaylor (c:L) (u:high 1 (y+φ (C c))):
    high 3 (φ X*d.d1 y+(y+φ (C c))+φ X^2*d.d2 y):=by
   obtain ⟨p,q,qn,eq⟩:=u
   have n:φ q≠0:=(_root_.map_ne_zero_iff _ (IsFractionRing.injective L[X] E)).mpr
      (by intro h;rw [h,eval_zero] at qn;exact qn rfl)
   let r:=φ p/φ q
   have er:φ q*r=φ p:=mul_div_cancel₀ _ n
   have reg:high 0 r:=⟨p,q,qn,by rwa [pow_zero,one_mul]⟩
   have z:=(regular12 N reg).2
   have h:y+φ (C c)=φ X*r:=by
     apply mul_left_cancel₀ n
     rw [eq,map_mul,pow_one,mul_left_comm,er]
   have d1:=congrArg d.d1 h
   have d2:=congrArg d.d2 h
   rw [map_add,d.m1,N.map1,N.map1] at d1
   rw [map_add,d.m2,N.map2,N.map2,N.map1] at d2
   simp only [hasseDeriv_one,derivative_X,derivative_C,map_zero,map_one,one_mul,add_zero] at d1 d2
   have ax:hasseDeriv 2 (X:L[X])=0:=by ext i;rw [hasseDeriv_coeff,coeff_X];simp
   have ac:hasseDeriv 2 (C c)=0:=by ext i;rw [hasseDeriv_coeff,coeff_C];simp
   simp only [ax,ac,map_zero,add_zero,zero_mul] at d2
   rw [h,d1,d2]
   have w:=high.mul (high.axis 3) z
   rw [map_pow] at w
   convert w using 1
   linear_combination (φ X*r+φ X^2*d.d1 r)*CharTwo.two_eq_zero (R:=E)
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
