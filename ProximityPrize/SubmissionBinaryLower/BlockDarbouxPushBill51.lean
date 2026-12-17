import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushVal51
import ProximityPrize.SubmissionBinaryLower.BlockDarbouxPushInf51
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
structure Point (m:Measure L) where
  pt:Pair m
  cap:ℝ
  pos:0< cap

variable {m:Measure L}
namespace Point
def depth (a b:Point m):ℝ:=
  if a.pt.det b.pt=0 then min a.cap b.cap
    else min (min a.cap b.cap) (m.val (a.pt.det b.pt))

theorem spec (a b:Point m) (t:ℝ):t≤ a.depth b ↔
    t≤ a.cap∧t≤ b.cap∧richV m (a.pt.det b.pt) t:=by
  by_cases e:a.pt.det b.pt=0
  · simp [depth,e,richV,le_min_iff]
  simp [depth,e,richV,le_min_iff,and_assoc]

theorem self (a:Point m):a.depth a=a.cap:=by simp [depth,a.pt.self]
theorem sym (a b:Point m):a.depth b=b.depth a:=by
  unfold depth
  rw [Pair.sym,min_comm a.cap]
theorem enough (a b:Point m):richV m (a.pt.det b.pt) (a.depth b):=
  ((a.spec b _).mp le_rfl).2.2
def paths (m:Measure L):Paths (Point m) where
  d:=depth
  self:=fun u=>by rw [u.self];exact u.pos
  nn:=fun a b=>(spec _ _ _).mpr ⟨a.pos.le,b.pos.le,a.pt.ok b.pt⟩
  sym:=sym
  tree:=by
    intro a b c
    have l:=(a.spec b _).mp le_rfl
    have r:=(b.spec c _).mp le_rfl
    apply (a.spec c _).mpr
    exact ⟨(min_le_left _ _).trans l.1,(min_le_right _ _).trans r.2.1,
      a.pt.cross b.pt c.pt (l.2.2.mono (min_le_left _ _)) (r.2.2.mono (min_le_right _ _))⟩

theorem near (a b:Point m):0< a.depth b ↔
    a.pt.det b.pt=0∨0< m.val (a.pt.det b.pt):=by
  by_cases e:a.pt.det b.pt=0
  · simp [depth,e,a.pos,b.pos]
  simp [depth,e,a.pos,b.pos]
end Point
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
theorem indexed {F:Type} {n:ℕ} (s:Multiset F) (e:s.card=n):
    ∃r:Fin n→ F,s=↑(List.ofFn r):=by
  have eq:n=s.toList.length:=by rw [Multiset.length_toList,e]
  rw [eq]
  exact ⟨s.toList.get,by rw [List.ofFn_get,Multiset.coe_toList]⟩

theorem multiset_prod {F M:Type} [CommMonoid M] {n:ℕ} {s:Multiset F}
    {r:Fin n→ F} (eq:s=↑(List.ofFn r)) (f:F→ M):
    (s.map f).prod=∏i,f (r i):=by
  rw [eq,Multiset.map_coe,Multiset.prod_coe,List.map_ofFn,List.prod_ofFn]
  rfl

variable (m:Measure L)

theorem normal (x:E): ∃ r:Pair m,r.y≠0∧r.x=r.y*x:=by
  by_cases hx:richV m x 0
  · exact ⟨⟨x,1,hx,Or.inr (richV.one m).ge,Or.inr ⟨one_ne_zero,richV.one m⟩⟩,
      one_ne_zero,(one_mul x).symm⟩
  have xn:x≠0:=fun e=>hx (Or.inl e)
  have vn:m.val x<0:=lt_of_not_ge (fun e=>hx (Or.inr e))
  have ip:0≤ m.val x⁻¹:=by
    have e:=m.prod (inv_ne_zero xn) xn
    rw [inv_mul_cancel₀ xn,richV.one] at e
    linarith
  exact ⟨⟨1,x⁻¹,Or.inr (richV.one m).ge,Or.inr ip,Or.inl ⟨one_ne_zero,richV.one m⟩⟩,
    inv_ne_zero xn,(inv_mul_cancel₀ xn).symm⟩

structure Fac (m:Measure L) (p:L[X][X]) (d:ℕ) where
  α:Fin d→ Pair m
  z:E
  nz:z≠0
  val: ∀u v:E,v≠0→form (p.map ι) d u v=z*∏i,(u*(α i).y-v*(α i).x)

variable {m} {p:L[X][X]} {d:ℕ}

structure Resolves (h:Fac m p d):Prop where
  fin: ∀i,(h.α i).y≠0
  zero: ∀i,(p.map ι).eval ((h.α i).x/(h.α i).y)=0
  res: ∀(q:L[X][X]) (e:ℕ),q.natDegree≤ e →
    ι (resultant p q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y

theorem fac_exact (m:Measure L) (ne:p≠0) (pd:p.natDegree=d):
    ∃h:Fac m p d,Resolves h:=by
  let f:=p.map ι
  have fd:f.natDegree=d:=(natDegree_map_eq_of_injective inject _).trans pd
  have fn:f.leadingCoeff≠0:=by
    unfold f
    rw [leadingCoeff_map_of_injective inject]
    exact inj0 (leadingCoeff_ne_zero.mpr ne)
  have fs:=IsAlgClosed.splits f
  obtain ⟨r,re⟩:=indexed f.roots (fs.natDegree_eq_card_roots.symm.trans fd)
  have poly:f=C f.leadingCoeff * ∏i,(X-C (r i)):=
    fs.eq_prod_roots.trans (congrArg (C f.leadingCoeff * ·) (multiset_prod re _))
  choose a af ae using fun i=>normal m (r i)
  have ra (i):(a i).x/(a i).y=r i:=by
    rw [ae];field_simp [af]
  let D:=∏i,(a i).y
  have dn:D≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>af i
  have val (u v:E) (vn:v≠0):
      form f d u v=f.leadingCoeff/D*∏i,(u*(a i).y-v*(a i).x):=by
    rw [form_eval f d u v vn fd.le]
    have ev:=congrArg (eval (u/v)) poly
    simp only [eval_mul,eval_C,eval_prod,eval_sub,eval_X] at ev
    rw [ev]
    have e (i):u*(a i).y-v*(a i).x=((u/v-r i)*v)*(a i).y:=by
      rw [ae];field_simp
    simp only [e,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    change _=_/D*(_*D)
    field_simp
  refine ⟨⟨a,_,div_ne_zero fn dn,val⟩,af, ?_, ?_⟩
  · intro i
    change f.eval ((a i).x/(a i).y)=0
    rw [ra,poly,eval_mul,eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp))
  · intro q e qe
    change ι (resultant p q d e)=(f.leadingCoeff/D)^e*∏i,form (q.map ι) e (a i).x (a i).y
    have qd:(q.map ι).natDegree≤e:=natDegree_map_le.trans qe
    have r0:=resultant_eq_prod_eval f (q.map ι) e qd fs
    rw [fd,multiset_prod re] at r0
    rw [←resultant_map_map,r0]
    simp only [fun i=>form_eval (q.map ι) e (a i).x (a i).y (af i) qd,ra,
      Finset.prod_mul_distrib,Finset.prod_pow]
    change _=(_/D)^e*(D^e*_)
    rw [div_pow];field_simp

def far (m:Measure L):Pair m:=
  ⟨1,0,Or.inr (richV.one m).ge,Or.inl rfl,Or.inl ⟨one_ne_zero,richV.one m⟩⟩

theorem fac_any (m:Measure L) (ne:p≠0) (pd:p.natDegree≤ d):
    Nonempty (Fac m p d):=by
  obtain ⟨h,_⟩:=fac_exact m ne (rfl:p.natDegree=_)
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le pd
  refine ⟨⟨Fin.append h.α (fun _:Fin k=>far m),h.z,h.nz,?_⟩⟩
  intro u v vn
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,far,mul_zero,mul_one,zero_sub,
    CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [←mul_assoc, ←h.val _ _ vn]
  have fd:=natDegree_map_eq_of_injective inject p
  rw [form_eval _ _ _ _ vn (fd.le.trans (Nat.le_add_right _ _)),
    form_eval _ _ _ _ vn fd.le,pow_add]
  ring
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
def seed (m:Measure L) (x:L):Pair m:=
  ⟨ι (C x),1,richV.pol m _,Or.inr (richV.one m).ge,Or.inr ⟨one_ne_zero,richV.one m⟩⟩

theorem seed_sep (m:Measure L) {x y:L} (hn:x≠y):
    (seed m x).det (seed m y)≠0∧m.val ((seed m x).det (seed m y))=0:=by
  have d:(seed m x).det (seed m y)=ι (C (x-y)):=by
    simp [seed,Pair.det]
  rw [d]
  have n:C (x-y)≠(0:L[X]):=C_ne_zero.mpr (sub_ne_zero.mpr hn)
  refine ⟨inj0 n,?_⟩
  have ne: ¬(C (x-y):L[X]).IsRoot 0:=by
    simp only [IsRoot,eval_C];exact sub_ne_zero.mpr hn
  rw [m.pol n,rootMultiplicity_eq_zero ne,Nat.cast_zero]

variable {m:Measure L} {d:ℕ} {p:L[X][X]}
theorem outside [Infinite L] {A:Type} [Fintype A] (α:A→ Pair m):
    ∃x:L, ∀i,(seed m x).det (α i)≠0∧m.val ((seed m x).det (α i))=0:=by
  let r (a:Pair m):Point m:=⟨a,1,one_pos⟩
  let bad (i:A):Set L:={x:L | 0<(r (seed m x)).depth (r (α i))}
  have fb (i:A):(bad i).Finite:=by
    apply Set.Subsingleton.finite
    intro x hx y hy
    by_contra h
    obtain ⟨ne,z⟩:=seed_sep m h
    have e:0<(r (seed m x)).depth (r (seed m y)):=
      (Point.paths m).residue (u:=r (seed m x)) (z:=r (α i)) (v:=r (seed m y)) hx hy
    exact (not_lt.mpr z.le) (((r _).near _).mp e |>.resolve_left ne)
  obtain ⟨x,hx⟩:=(Set.finite_iUnion fb).exists_notMem
  refine ⟨x,?_⟩
  intro i
  have h: ¬ 0<(r (seed m x)).depth (r (α i)):=
    fun e=>hx (Set.mem_iUnion.mpr ⟨i,e⟩)
  rw [Point.near] at h
  have ne:(seed m x).det (α i)≠0:=fun e=>h (Or.inl e)
  exact ⟨ne,le_antisymm (le_of_not_gt (fun e=>h (Or.inr e))) (((seed m x).ok _).val ne)⟩
namespace Fac
variable (h:Fac m p d)

theorem valPair (u:Pair m) (un:u.y≠0):
    form (p.map ι) d u.x u.y=h.z*∏i,u.det (h.α i):=h.val _ _ un

theorem pointValue (u:Pair m) (un:u.y≠0)
    (fn:form (p.map ι) d u.x u.y≠0):
    (∀i,u.det (h.α i)≠0)∧m.val (form (p.map ι) d u.x u.y)=
      m.val h.z+∑i,m.val (u.det (h.α i)):=by
  rw [h.valPair u un] at fn ⊢
  have pn:=right_ne_zero_of_mul fn
  have sn:=Finset.prod_ne_zero_iff.mp pn
  exact ⟨fun i=>sn i (Finset.mem_univ _),
    (m.prod h.nz pn).trans (congrArg (m.val h.z+·) (richV.prod_val _ _ sn))⟩

theorem nn [Infinite L]:0≤ m.val h.z:=by
  obtain ⟨x,hx⟩:=outside h.α
  have n:(seed m x).y≠0:=one_ne_zero
  have ev:=h.valPair (seed m x) n
  have pn:(∏i,(seed m x).det (h.α i))≠0:=Finset.prod_ne_zero_iff.mpr
    (fun i _=>(hx i).1)
  have vn:form (p.map ι) d (seed m x).x (seed m x).y ≠0:=by
    rw [ev];exact mul_ne_zero h.nz pn
  have r:richV m (form (p.map ι) d (seed m x).x (seed m x).y) 0:=by
    change richV m (form (p.map ι) d (ι (C x)) 1) 0
    simpa only [form_map,map_one] using richV.pol m (form p d (C x) 1)
  have e:=r.val vn
  rw [(h.pointValue _ n vn).2] at e
  simpa only [fun i=>(hx i).2,Finset.sum_const_zero,add_zero] using e

theorem overAt (u:Pair m) (un:u.y≠0):
    richV m (form (p.map ι) d u.x u.y) (m.val h.z):=by
  by_cases e:form (p.map ι) d u.x u.y=0
  · exact Or.inl e
  rw [richV]
  right
  obtain ⟨pn,w⟩:=h.pointValue u un e
  rw [w]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _=>(u.ok _).val (pn i))

theorem vanish [Infinite L] (pd:p.natDegree≤ d) (v:0< m.val h.z):
    p.map (evalRingHom 0)=0:=by
  apply eq_of_infinite_eval_eq
  apply Set.infinite_univ.mono
  intro x _
  change (p.map (evalRingHom 0)).eval x=eval x (0:L[X])
  have e:(p.map (evalRingHom 0)).eval x=(p.eval (C x)).eval 0:=by
    simpa using eval_map_apply (p:=p) (evalRingHom 0) (C x)
  rw [e,eval_zero]
  have z:=h.overAt (seed m x) one_ne_zero
  change richV m (form (p.map ι) d (ι (C x)) 1) _ at z
  rw [form_one _ _ _ (natDegree_map_le.trans pd),eval_map_apply] at z
  by_cases ne:p.eval (C x)=0
  · rw [ne,eval_zero]
  have z':=v.trans_le (z.val (inj0 ne))
  rw [m.pol ne,Nat.cast_pos,rootMultiplicity_pos ne] at z'
  exact z'
end Fac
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
theorem shallow (m:Measure L) {A:Type} [Fintype A] (r:A→ℝ) (rn:∀i,0< r i):
    ∃ t:E,t≠0∧0< m.val t ∧ ∀i,m.val t< r i:=by
  obtain ⟨n,hn⟩:=exists_nat_gt (∑i,(r i)⁻¹)
  have np:0<(n:ℝ):=lt_of_le_of_lt (Finset.sum_nonneg fun i _=>(inv_pos.mpr (rn i)).le) hn
  obtain ⟨t,te⟩:=IsAlgClosed.exists_pow_nat_eq (ι (X:L[X]))
    (n:=n) (by exact_mod_cast np)
  have ne:t≠0:=by
    intro e
    rw [e,zero_pow (Nat.ne_of_gt (by exact_mod_cast np))] at te
    exact inj0 X_ne_zero te.symm
  have v:(n:ℝ)*m.val t=1:=by
    rw [←richV.pow_val m ne,te,m.pol X_ne_zero]
    have x:(X:L[X]).rootMultiplicity 0=1:=by
      simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
    rw [x,Nat.cast_one]
  refine ⟨t,ne,pos_of_mul_pos_right (v.symm ▸ zero_lt_one) np.le,?_⟩
  intro i
  have iw:(r i)⁻¹ < (n:ℝ):=lt_of_le_of_lt (Finset.single_le_sum
    (f:=fun i=>(r i)⁻¹) (fun j _=>(inv_pos.mpr (rn j)).le) (Finset.mem_univ _)) hn
  apply lt_of_mul_lt_mul_left _ np.le
  rw [v]
  exact (inv_lt_iff_one_lt_mul₀ (rn i)).mp iw
variable {m:Measure L}

theorem probed (u v:Point m) (t w:E) (tn:t≠0) (tp:0< m.val t)
    (lt:m.val t< u.depth v∨u.depth v≤0)
    (wn:w≠0) (we:m.val w=0):
    u.pt.det v.pt+t*w≠0∧m.val (u.pt.det v.pt+t*w)=(Point.paths m).near u v*m.val t:=by
  have tw:m.val (t*w)=m.val t:=by rw [m.prod tn wn,we,add_zero]
  change _∧_=(if 0< u.depth v then (1:ℝ) else 0)*_
  rcases lt with lt|no
  · rw [if_pos (tp.trans lt),one_mul,add_comm]
    have e:=richV.strict m (mul_ne_zero tn wn) (u.enough v) (by rwa [tw])
    exact ⟨e.1,e.2.trans tw⟩
  · have ne:u.pt.det v.pt≠0:=by
      intro c;exact (not_lt.mpr no) ((u.near v).mpr (Or.inl c))
    have ev:m.val (u.pt.det v.pt)=0:=le_antisymm
      (le_of_not_gt fun q=>(not_lt.mpr no) ((u.near v).mpr (Or.inr q))) ((u.pt.ok _).val ne)
    rw [if_neg (not_lt.mpr no),zero_mul]
    have e:=richV.strict m ne (show richV m (t*w) (m.val t) from Or.inr tw.ge) (by rwa [ev])
    exact ⟨e.1,e.2.trans ev⟩

theorem probe [Infinite L] (u:Point m) {A:Type} [Fintype A] (β:A→ Point m) (e:ℕ):
    ∃ (x y:E) (t:ℝ),y≠0∧richV m x 0∧richV m y 0∧0< t∧e*t<1 ∧
      ∀i,(x*(β i).pt.y-y*(β i).pt.x)≠0 ∧
        m.val (x*(β i).pt.y-y*(β i).pt.x)=(Point.paths m).near u (β i)*t:=by
  let γ:Option A→ Point m:=fun i=>i.elim ⟨far m,1,one_pos⟩ β
  let r:Option A→ℝ:=fun i=> if 0< u.depth (γ i) then u.depth (γ i) else 1
  let s:ℝ:=((e:ℝ)+1)⁻¹
  have sp:0< s:=by unfold s;positivity
  obtain ⟨t,tn,tp,tb⟩:=shallow m (fun i=>min s (r i)) (fun i=>by
    apply lt_min sp
    dsimp [r];split <;> first | assumption | exact one_pos)
  obtain ⟨c,hc⟩:=outside (fun i=>(γ i).pt)
  let a:=seed m c
  let x:=u.pt.x+t*a.x
  let y:=u.pt.y+t*a.y
  have d (i:Option A):(x*(γ i).pt.y-y*(γ i).pt.x)≠0 ∧
        m.val (x*(γ i).pt.y-y*(γ i).pt.x)=(Point.paths m).near u (γ i)*m.val t:=by
    rw [show x*(γ i).pt.y-y*(γ i).pt.x=u.pt.det (γ i).pt+t*(a.det (γ i).pt)
      by unfold x y Pair.det;ring]
    apply probed _ _ _ _ tn tp _ (hc i).1 (hc i).2
    rcases lt_or_ge 0 (u.depth (γ i)) with h|h
    · left;simpa only [r,if_pos h] using (lt_min_iff.mp (tb i)).2
    · exact Or.inr h
  have yn:y≠0:=by
    intro hy
    have dn:=(d none).1
    change x*0 - y*1 ≠0 at dn
    simp [hy] at dn
  have tzero:richV m t 0:=Or.inr tp.le
  refine ⟨x,y,m.val t,yn,u.pt.okx.add (tzero.dot a.okx),u.pt.oky.add (tzero.dot a.oky),
    tp,?_,fun i=>d (some i)⟩
  have h:=(lt_min_iff.mp (tb none)).1
  unfold s at h
  rw [←one_div] at h;have h':=(lt_div_iff₀ (by positivity:0<(e:ℝ)+1)).mp h
  linarith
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
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}

theorem congr_one (eq:p.map (evalRingHom 0)=q.map (evalRingHom 0)) {x y:E}
    (xo:richV m x 0) (yo:richV m y 0) (n:ℕ):
    richV m (form (p.map ι) n x y - form (q.map ι) n x y) 1:=by
  unfold form
  rw [←Finset.sum_sub_distrib]
  apply richV.sum
  intro i _
  have ep:(p.coeff i-q.coeff i).eval 0=0:=by
    have e:=congrArg (fun r:L[X]=>r.coeff i) eq
    simpa [sub_eq_zero] using e
  have v:richV m (ι (p.coeff i-q.coeff i)) 1:=by
    by_cases ne:p.coeff i-q.coeff i=0
    · left;rw [ne,map_zero]
    right
    rw [m.pol ne]
    exact_mod_cast (rootMultiplicity_pos ne).mpr (show IsRoot _ _ from ep)
  rw [coeff_map,coeff_map,←sub_mul,←sub_mul,←map_sub]
  exact ((v.mul (xo.pow i)).mul (yo.pow (n-i))).mono (by simp)
namespace Fac
variable (h:Fac m p e)

def points (h:Fac m p e) (R:ℝ) (rp:0< R) (i:Fin e):Point m:=⟨h.α i,R,rp⟩

theorem measure (u:Point m) (R:ℝ) (rp:0< R) {x y:E} (yn:y≠0) {t:ℝ}
    (w:∀i,(x*(h.α i).y-y*(h.α i).x)≠0 ∧
        m.val (x*(h.α i).y-y*(h.α i).x)=(Point.paths m).near u (h.points R rp i)*t):
    form (p.map ι) e x y≠0 ∧
    m.val (form (p.map ι) e x y)=m.val h.z+(Point.paths m).count u (h.points R rp)*t:=by
  rw [h.val _ _ yn]
  have np:(∏i,(x*(h.α i).y-y*(h.α i).x))≠0:=
    Finset.prod_ne_zero_iff.mpr (fun i _=>(w i).1)
  refine ⟨mul_ne_zero h.nz np,?_⟩
  rw [m.prod h.nz np,richV.prod_val _ _ (Finset.prod_ne_zero_iff.mp np)]
  simp only [Paths.count,Finset.sum_mul,fun i=>(w i).2]

theorem noCost [Infinite L] (pd:p.natDegree≤ e) (pn:p.map (evalRingHom 0)≠0):
    m.val h.z=0:=
  le_antisymm (le_of_not_gt (fun e=>pn (h.vanish pd e))) h.nn
theorem same [Infinite L] (h':Fac m q e)
    (pd:p.natDegree≤ e) (qd:q.natDegree≤ e)
    (pn:p.map (evalRingHom 0)≠0)
    (eq:q.map (evalRingHom 0)=p.map (evalRingHom 0))
    (u:Point m) (R:ℝ) (rp:0< R):
    (Point.paths m).count u (h'.points R rp)=(Point.paths m).count u (h.points R rp):=by
  let pair:Fin e ⊕ Fin e→Point m:=Sum.elim (h.points R rp) (h'.points R rp)
  obtain ⟨x,y,t,yn,xo,yo,tp,tu,hp⟩:=probe u pair e
  obtain ⟨n,v⟩:=h.measure u R rp yn (x:=x) (t:=t) (fun i=>hp (Sum.inl i))
  have v':=(h'.measure u R rp yn (x:=x) (t:=t) (fun i=>hp (Sum.inr i))).2
  rw [h.noCost pd pn,zero_add] at v
  rw [h'.noCost qd (eq.symm ▸ pn),zero_add] at v'
  have lim:m.val (form (p.map ι) e x y)<1:=by
    rw [v]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right _ tp.le) tu
    suffices (Point.paths m).count u (h.points R rp) ≤ ∑_i:Fin e,(1:ℝ) by simpa using this
    apply Finset.sum_le_sum
    intro i _
    unfold Paths.near
    split <;> norm_num
  have e':=(richV.strict m n (congr_one eq xo yo e) lim).2
  rw [add_comm,sub_add_cancel,v',v] at e'
  exact mul_right_cancel₀ tp.ne' e'
end Fac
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
theorem form_far {R:Type} [CommRing R] (p:R[X]) (e:ℕ):
    form p e 1 0=p.coeff e:=by
  unfold form
  rw [Finset.sum_eq_single_of_mem e (Finset.mem_range.mpr (by omega))]
  · simp
  intro i hi ne
  have:=Finset.mem_range.mp hi
  rw [zero_pow (by omega:e-i≠0),mul_zero]

variable {m:Measure L} {e:ℕ} {p q:L[X][X]}

theorem Fac.anyValue (h:Fac m p e) (u v:E):
    form (p.map ι) e u v=h.z*∏i,(u*(h.α i).y-v*(h.α i).x):=by
  let f:E[X]:=form ((p.map ι).map C) e (C u) X
  let b:E[X]:=C h.z * ∏i,(C (u*(h.α i).y)-X*C (h.α i).x)
  have fe (x:E):f.eval x=form (p.map ι) e u x:=by
    change (evalRingHom x) f=_
    simp only [f,form,map_sum,map_mul,map_pow,coeff_map,coe_evalRingHom,eval_C,eval_X]
  have be (x:E):b.eval x=h.z*∏i,(u*(h.α i).y-x*(h.α i).x):=by
    simp only [b,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
  have eq:f=b:=by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_univ.diff (Set.finite_singleton (0:E))).mono ?_
    rintro x ⟨_,xn⟩
    exact (fe x).trans ((h.val _ _ xn).trans (be x).symm)
  exact (fe v).symm.trans ((congrArg (eval v) eq).trans (be v))
variable {d:ℕ} {g:L[X][X]}

structure Covers (h:Fac m g d):Prop where
  roots: ∀i,((h.α i).y≠0∧(g.map ι).eval ((h.α i).x/(h.α i).y)=0) ∨
    (g.natDegree< d∧h.α i=far m)
  res: ∀(q:L[X][X]) (e:ℕ),q.natDegree≤ e →
    ι (resultant g q d e)=h.z^e*∏i,form (q.map ι) e (h.α i).x (h.α i).y

theorem fac_pad (m:Measure L) (ne:g≠0) (gd:g.natDegree≤ d):
    ∃ h:Fac m g d,Covers h:=by
  obtain ⟨h,t⟩:=fac_exact m ne (rfl:g.natDegree=_)
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le gd
  let α:Fin (g.natDegree+k)→ Pair m:=Fin.append h.α (fun _:Fin k=>far m)
  have f (i:Fin g.natDegree):α (Fin.castAdd k i)=h.α i:=by simp [α]
  have z (i:Fin k):α (Fin.natAdd g.natDegree i)=far m:=by simp [α]
  have val (u v:E) (vn:v≠0):form (g.map ι) (g.natDegree+k) u v=
      h.z*∏i,(u*(α i).y-v*(α i).x):=by
    rw [Fin.prod_univ_add]
    simp only [f,z,far,mul_zero,mul_one,zero_sub,
      CharTwo.neg_eq,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    rw [←mul_assoc, ←h.val _ _ vn]
    have fd:=natDegree_map_eq_of_injective inject g
    rw [form_eval _ _ _ _ vn (fd.le.trans (Nat.le_add_right _ _)),
      form_eval _ _ _ _ vn fd.le,pow_add]
    ring
  refine ⟨⟨α,h.z,h.nz,val⟩,?_,?_⟩
  · intro i
    change ((α i).y≠0∧(g.map ι).eval ((α i).x/(α i).y)=0) ∨
      (g.natDegree< g.natDegree+k∧α i=far m)
    cases i using Fin.addCases with
    | left i=>rw [f];exact Or.inl ⟨t.fin _,t.zero _⟩
    | right i=>exact Or.inr ⟨by have:=i.isLt;omega,z i⟩
  · intro q e qd
    change ι (resultant g q (g.natDegree+k) e)=h.z^e*
      ∏i,form (q.map ι) e (α i).x (α i).y
    rw [resultant_add_left_deg _ _ _ _ _ le_rfl,CharTwo.neg_eq,
      one_pow,one_mul,map_mul,map_pow,t.res q e qd,Fin.prod_univ_add]
    simp only [f,z,far,form_far,coeff_map,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    ring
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
variable {m:Measure L} {e:ℕ} {p q:L[X][X]}
namespace Fac
variable (h:Fac m p e)

theorem upper (u:Point m) (R:ℝ) (rp:0< R)
    (fn:form (p.map ι) e u.pt.x u.pt.y≠0):
    m.val h.z+∑i,u.depth (h.points R rp i)≤m.val (form (p.map ι) e u.pt.x u.pt.y):=by
  have eq:form (p.map ι) e u.pt.x u.pt.y=h.z*∏i,u.pt.det (h.α i):=h.anyValue _ _
  rw [eq] at fn ⊢
  have ne:=right_ne_zero_of_mul fn
  have pn (i:Fin e):=Finset.prod_ne_zero_iff.mp ne i (Finset.mem_univ _)
  rw [m.prod h.nz ne,richV.prod_val _ _ (Finset.prod_ne_zero_iff.mp ne)]
  exact add_le_add_right (Finset.sum_le_sum (fun i _=>(u.enough (h.points R rp i)).val (pn i))) _

theorem lower [Infinite L] (u:Point m) (un:u.pt.y≠0) (R:ℝ) (rp:0< R)
    {t:ℝ} (uc:t≤ u.cap) (rc:t≤ R)
    (good:richV m (form (p.map ι) e u.pt.x u.pt.y) t):
    t≤ m.val h.z+∑i,u.depth (h.points R rp i):=by
  by_contra! no
  have sm (i:Fin e):u.depth (h.points R rp i)< t:=by
    apply lt_of_le_of_lt _ no
    apply le_add_of_nonneg_of_le h.nn
    exact Finset.single_le_sum (f:=fun i=>u.depth (h.points R rp i))
      (fun j _=>(Point.paths m).nn u (h.points R rp j)) (Finset.mem_univ _)
  have all (i:Fin e):u.pt.det (h.α i)≠0 ∧
      m.val (u.pt.det (h.α i))=u.depth (h.points R rp i):=by
    have cap:t≤ min u.cap (h.points R rp i).cap:=le_min uc rc
    have ne:u.pt.det (h.points R rp i).pt≠0:=by
      intro c
      have l:=sm i
      rw [Point.depth,if_pos c] at l
      exact not_lt.mpr cap l
    have l:=sm i
    rw [Point.depth,if_neg ne] at l ⊢
    have h':=(min_lt_iff.mp l).resolve_left (not_lt.mpr cap)
    exact ⟨ne,(min_eq_right (h'.le.trans cap)).symm⟩
  have n:form (p.map ι) e u.pt.x u.pt.y≠0:=by
    rw [h.valPair _ un]
    exact mul_ne_zero h.nz (Finset.prod_ne_zero_iff.mpr (fun i _=>(all i).1))
  have g:=good.val n
  rw [(h.pointValue _ un n).2] at g
  simp only [fun i=>(all i).2] at g
  exact not_lt.mpr g no
end Fac

theorem credit {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:Covers h)
    (pq:p.natDegree≤ e)
    (rn:resultant g p d e ≠0):
    (∀j,form (p.map ι) e (h.α j).x (h.α j).y ≠0) ∧
    ((resultant g p d e).rootMultiplicity 0:ℝ)=
      m.val h.z*(Fintype.card (Fin e):ℝ)+∑j,m.val (form (p.map ι) e (h.α j).x (h.α j).y):=by
  have n:=inj0 rn
  rw [r.res p e pq] at n
  have ne:=right_ne_zero_of_mul n
  have ns:=Finset.prod_ne_zero_iff.mp ne
  refine ⟨fun i=>ns i (Finset.mem_univ _),?_⟩
  rw [←m.pol rn,r.res p e pq,m.prod (pow_ne_zero _ h.nz) ne,richV.prod_val _ _ ns,
    richV.pow_val m h.nz,Fintype.card_fin,mul_comm (e:ℝ)]

theorem amend {g:L[X][X]} {d:ℕ} (h:Fac m g d) (r:Covers h)
    (pd:p.natDegree≤ e) (qd:q.natDegree≤ e) (dv:g∣q-p) (top:g.natDegree< d→ q.coeff e=p.coeff e) (i:Fin d):
    form (q.map ι) e (h.α i).x (h.α i).y =
    form (p.map ι) e (h.α i).x (h.α i).y:=by
  rcases r.roots i with ⟨fin,zero⟩ | ⟨lt,atF⟩
  case inr=>
    rw [atF]
    simp only [far,form_far,coeff_map,top lt]
  rw [form_eval _ _ _ _ fin (natDegree_map_le.trans qd),
    form_eval _ _ _ _ fin (natDegree_map_le.trans pd)]
  obtain ⟨z,hz⟩:=dv
  rw [sub_eq_iff_eq_add.mp hz,Polynomial.map_add,Polynomial.map_mul,
    eval_add,eval_mul,zero,zero_mul,zero_add]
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
theorem normalized (m:Measure L) {p:L[X]} (pn:p.eval 0≠0):
    ι p≠0∧m.val (ι p)=0:=by
  have n:p≠0:=by intro e;simp [e] at pn
  exact ⟨inj0 n,by rw [m.pol n,rootMultiplicity_eq_zero pn,Nat.cast_zero]⟩

theorem atLeast (m:Measure L) {p:L[X]} {n:ℕ} (dv:X^n∣p):
    richV m (ι p) (n:ℝ):=by
  obtain ⟨q,rfl⟩:=dv
  have v:richV m (ι (X:L[X])) 1:=by
    right
    rw [m.pol X_ne_zero]
    have z:((X:L[X]).rootMultiplicity 0)=1:=by
      simpa using rootMultiplicity_X_sub_C (x:=(0:L)) (y:=0)
    rw [z,Nat.cast_one]
  rw [map_mul,map_pow]
  exact ((v.pow n).mul (richV.pol m q)).mono (by simp)

namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
  {P Q:I→ L[X]} {a k M:I→ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)
def tag (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i) (i:I):Point m:=
  ⟨⟨ι (P i),ι (Q i),richV.pol m _,richV.pol m _,
      (v.pq i).imp (normalized m) (normalized m)⟩,(M i:ℝ),by exact_mod_cast pos i⟩

theorem det (i j:I):
    (v.tag m pos i).pt.det (v.tag m pos j).pt=ι (P i*Q j - Q i*P j):=by
  simp [tag,Pair.det]

theorem depth (i j:I):
    (v.tag m pos i).depth (v.tag m pos j)=kernel P Q M i j:=by
  unfold Point.depth kernel
  rw [v.det]
  change (if _ then min (M i:ℝ) (M j:ℝ) else min (min (M i:ℝ) (M j:ℝ)) _)=_
  by_cases n:P i*Q j-Q i*P j=0
  · simp [n]
  rw [if_neg (inj0 n),if_neg n,m.pol n];simp [min_assoc]

theorem meet (i j:I) (h:0<(v.tag m pos i).depth (v.tag m pos j)):
    (P i*Q j-Q i*P j).eval 0=0:=by
  rw [Point.near,v.det] at h
  by_contra n
  exact (not_lt.mpr (normalized m n).2.le) (h.resolve_left (normalized m n).1)

theorem fn' (i:I):
    form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y ≠0:=by
  simpa only [form_map,tag] using inj0 (v.fn i)
theorem value (i:I):
    m.val (form (g.map ι) d (v.tag m pos i).pt.x (v.tag m pos i).pt.y)=(a i:ℝ):=by
  change m.val (form (g.map ι) d (ι (P i)) (ι (Q i)))=_
  rw [←form_map,m.pol (v.fn i),v.eq i]

theorem exacts [Infinite L] (h:Fac m g d) {R:ℝ} (rp:0< R)
    (mr:∀i,(M i:ℝ)≤ R) (i:I):
    (a i:ℝ)=m.val h.z+∑j,(v.tag m pos i).depth (h.points R rp j):=by
  have uc:(a i:ℝ)≤(M i:ℝ):=by exact_mod_cast (show a i≤M i by have e:=v.cap i;omega)
  have un:(v.tag m pos i).pt.y≠0:=inj0 (v.qn i)
  apply le_antisymm (h.lower _ un _ rp uc (uc.trans (mr i)) (Or.inr (v.value m pos i).ge))
  exact (h.upper _ _ rp (v.fn' m pos i)).trans (v.value m pos i).le

theorem charged [Infinite L] {R:ℝ} (rp:0< R)
    (mr:∀i,(M i:ℝ)≤ R) (u:Point m):
    ∃ B':L[X][X],B'.natDegree≤ e∧g∣B'-B∧(g.natDegree< d→ B'.coeff e=B.coeff e) ∧
      ∀h':Fac m B' e,(Point.paths m).asks (v.tag m pos)
        (fun i=>2*(a i:ℝ)+(k i:ℝ)) u (m.val h'.z) (h'.points R rp):=by
  by_cases ex:∃i,0< u.depth (v.tag m pos i)
  · obtain ⟨i,hi⟩:=ex
    obtain ⟨B',bd,dv,top,all⟩:=v.charge i
    refine ⟨B',bd,dv,top,?_⟩
    intro h' j hj
    have e:0<(v.tag m pos i).depth (v.tag m pos j):=by
      have u₀:=Point.sym u (v.tag m pos i)
      have u₁:=Point.sym u (v.tag m pos j)
      exact (lt_min (hi.trans_eq u₀) hj).trans_le ((Point.paths m).tree _ u _)
    have cap:2*(a j:ℝ)+k j≤(M j:ℝ):=by exact_mod_cast v.cap j
    apply h'.lower (v.tag m pos j) (inj0 (v.qn j)) _ rp cap (cap.trans (mr j))
    have w:=atLeast m (all j (v.meet m pos i j e))
    rw [form_map] at w
    push_cast at w
    exact w
  · exact ⟨B,v.bd,by simp,fun _=>rfl,fun _ i hi=>(ex ⟨i,hi⟩).elim⟩
end Inputs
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
namespace Inputs
variable {I:Type} {g B:L[X][X]} {d e:ℕ}
  {P Q:I→ L[X]} {a k M:I→ℕ}
variable (v:Inputs g B d e P Q a k M) (m:Measure L) (pos:∀i,0< M i)

theorem chargeVert [Infinite L] (h:Fac m g d) {R:ℝ} (rp:0< R)
    (mr:∀i,(M i:ℝ)≤ R) (up:0< m.val h.z):
    ∃β:Fin e→ Point m,(Point.paths m).basal (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) β:=by
  have vanish:=h.vanish v.gd up
  have bn:=v.prim.resolve_left (not_not.mpr vanish)
  obtain ⟨f⟩:=fac_any m (show B≠0 by intro eq;simp [eq] at bn) v.bd
  refine ⟨f.points R rp,?_⟩
  intro u
  obtain ⟨q,qd,dv,top,all⟩:=v.charged m pos rp mr u
  have eq:q.map (evalRingHom 0)=B.map (evalRingHom 0):=by
    obtain ⟨z,ze⟩:=dv
    rw [sub_eq_iff_eq_add.mp ze,Polynomial.map_add,Polynomial.map_mul,vanish,zero_mul,zero_add]
  have qn:=eq.trans_ne bn
  obtain ⟨f'⟩:=fac_any m (show q≠0 by intro en;simp [en] at qn) qd
  refine ⟨f'.points R rp,?_,(f.same f' v.bd qd bn eq u R rp).le⟩
  rw [←f'.noCost qd qn]
  exact all f'

theorem chargeRoot [Infinite L] (h:Fac m g d) (r:Covers h) {R:ℝ} (rp:0< R)
    (mr:∀i,(M i:ℝ)≤ R) (j:Fin d):
    (Point.paths m).hit (v.tag m pos) (fun i=>2*(a i:ℝ)+k i) (h.points R rp j)
      (m.val (form (B.map ι) e (h.α j).x (h.α j).y)) (Fin e):=by
  obtain ⟨q,qd,dv,top,all⟩:=v.charged m pos rp mr (h.points R rp j)
  have change:=amend h r v.bd qd dv top j
  have n:=(credit h r v.bd v.rn).1 j
  rw [←change] at n ⊢
  obtain ⟨f⟩:=fac_any m (show q≠0 by intro en;simp [en,form] at n) qd
  exact ⟨m.val f.z,f.points R rp,f.nn,all f,f.upper (h.points R rp j) R rp n⟩

theorem positive [Infinite L] [Fintype I] (v:Inputs g B d e P Q a k M) (pos:∀i,0< M i)
    {β:ℝ} (cov:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
    2*s*(∑i,(4*(a i:ℝ)+k i)) ≤
      8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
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
  rw [eq] at cov ⊢
  exact (Point.paths m).price (a:=fun i=>(a i:ℝ)) (F:=Fin e)
    (v.tag m pos) (h.points R rp) (m.val h.z)
    (fun j=>m.val (form (B.map ι) e (h.α j).x (h.α j).y))
    h.nn (v.exacts m pos h rp mr) (v.chargeRoot m pos h r rp mr)
    (v.chargeVert m pos h rp mr) (credit h r v.bd v.rn).2.ge cov s
end Inputs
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
variable {I:Type} [Fintype I]

theorem trim (p:I→ Prop) [DecidablePred p] (f:I→ℝ) (van:∀i,¬p i→ f i=0):
    (∑i,f i)=∑i:Subtype p,f i:=by
  rw [←Fintype.sum_subtype_add_sum_subtype p f]
  simp only [fun i:{i//¬p i}=>van i i.property,Finset.sum_const_zero,add_zero]

theorem Cover.restrict {D:I→ I→ℝ} {k:I→ℝ} {b:ℝ} (h:Cover D k b) (p:I→ Prop)
    [DecidablePred p]:
    Cover (fun i j:Subtype p=>D i j) (fun i=>k i) b:=by
  intro c
  let v:I→ℝ:=fun i=>if e:p i then c ⟨i,e⟩ else 0
  have vi(i:Subtype p):v i=c i:=by simp [v,i.property]
  have z(i:I)(no:¬p i):v i=0:=by simp [v,no]
  have inner (i:I):(∑j,D i j*v j) = ∑j:Subtype p,D i j*c j:=by
    rw [trim p _ (fun j hj=>by simp [z j hj])]
    simp only [vi]
  have hc:=h v
  rw [trim p (fun i=>v i*k i) (fun i hi=>by simp [z i hi]),
      trim p (fun i=>v i*(∑j,D i j*v j)) (fun i hi=>by simp [z i hi])] at hc
  simpa only [inner,vi] using hc

namespace Inputs
variable {g B:L[X][X]} {d e:ℕ} {P Q:I→ L[X]} {a k M:I→ℕ}
theorem restrict (v:Inputs g B d e P Q a k M) (p:I→ Prop):
    Inputs g B d e (fun i:Subtype p=>P i) (fun i=>Q i) (fun i=>a i)
      (fun i=>k i) (fun i=>M i):=by
  refine ⟨v.gd,v.gn,v.bd,v.rn,v.prim,fun i=>v.qn i,fun i=>v.pq i,fun i=>v.fn i,
    fun i=>v.eq i,fun i=>v.cap i,?_⟩
  intro i
  obtain ⟨z,zd,zg,top,ze⟩:=v.charge i
  exact ⟨z,zd,zg,top,fun j=>ze j⟩

theorem bill [Infinite L] (v:Inputs g B d e P Q a k M)
    {β:ℝ} (cov:Cover (kernel P Q M) (fun i=>(k i:ℝ)) β) (s:ℝ):
    2*s*(∑i,(4*(a i:ℝ)+k i)) ≤
      8*((resultant g B d e).rootMultiplicity 0:ℝ)+β+s^2*(∑i,∑j,kernel P Q M i j):=by
  let p:=fun i=>0< M i
  letI:DecidablePred p:=fun i=>Nat.decLt 0 (M i)
  have zero (i:I) (hi:¬p i):M i=0:=Nat.eq_zero_of_not_pos hi
  have sm (i:I) (hi:¬p i):4*(a i:ℝ)+k i=0:=by
    have hc:=v.cap i
    rw [zero i hi] at hc
    simp [show a i=0 by omega,show k i=0 by omega]
  have sn (i:I) (hi:¬p i):(∑j,kernel P Q M i j)=0:=by
    simp [kernel,zero i hi]
  have se (i:I):(∑j,kernel P Q M i j)=∑j:Subtype p,kernel P Q M i j:=
    trim p _ (fun j hj=>by simp [kernel,zero j hj])
  rw [trim p _ sm,trim p _ sn]
  simp only [se]
  exact (v.restrict p).positive (fun i=>i.property) (cov.restrict p) s

#print axioms bill
end Inputs
end ProximityPrize.SubmissionBinaryLower.Darboux51.Push
end
end
