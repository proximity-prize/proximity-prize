import ProximityPrize.SubmissionLower.Aux88

section MergedPrice114
namespace Aux114
open Aux88
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open Lower6960.HelperPrefix (timesShape scaled_pair)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps)
open scoped Classical
variable {I:Ideal Ambient} {P Q:Jet} {s t b:Shape}
private theorem mem (act:Active I) (du:dual I) {n:ℕ} (hn:0<n)
    (h:orderOn I P n) : toJet P ∈ I := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h
  obtain ⟨a,ha,hs⟩:=h
  exact (act.prime.mem_or_mem ((Ideal.pow_le_self hn.ne' : I^n≤I) hs)).resolve_left ha

private theorem scale (act:Active I) (du:dual I) {n:ℕ} (h:orderOn I P n) (k:ℕ) :
    orderOn I (P^k) (n*k) := by
  simp only [orderOn,ite_eq_left du,sup_bot_eq] at h ⊢
  obtain ⟨a,ha,hs⟩:=h
  refine ⟨a^k,fun he=>ha (act.prime.mem_of_pow_mem k he),?_⟩
  rw [map_pow,←mul_pow,pow_mul]
  exact Ideal.pow_mem_pow hs k


private theorem pair (i:Fin 4) (act:Active I) (du:dual I) (cop:K1_14_3_2.ProperPair P Q)
    (js:s.J≤s.B) (jt:t.J≤t.B) (cs:RowCaps P s) (ct:RowCaps Q t)
    {a r:ℕ} (pa:0<a) (pr:0<r) (hp:orderOn I P a) (hq:orderOn I Q r) :
    a*r*sectionDegree I i ≤ pairCap s t i := by
  let : UniqueFactorizationMonoid Ambient := MvPolynomial.uniqueFactorizationMonoid (Fin 4)
  have hc:IsRelPrime (toJet (P^r)) (toJet (Q^a)):=by
    rw [map_pow,map_pow]
    exact (K1_14_2_2R.toJet_relPrime_of_properPair cop).pow_left.pow_right
  have ar:=Nat.mul_pos pa pr
  have le:=P1_7_4_2.sections (P^r) (Q^a) (timesShape r s) (timesShape a t)
    {I} i ((a*r)*(a*r)) (pow_ne_zero _ cop.left_ne) (pow_ne_zero _ cop.right_ne)
    hc (Nat.mul_le_mul_left r js) (Nat.mul_le_mul_left a jt)
    (Lower6960.PrefixRows.power_caps cop.left_ne cs r)
    (Lower6960.PrefixRows.power_caps cop.right_ne ct a) (Nat.mul_pos ar ar) (by
      intro J hj
      obtain rfl:=Finset.mem_singleton.mp hj
      have hh:=K1_14_2_2_4_4.proof _ _ _ act (a*r) ar (scale act du hp r)
        (by rw [mul_comm];exact scale act du hq a)
      rw [ite_eq_left du,pow_two] at hh
      exact ⟨act,fun _=>hh⟩)
  have sc:pairCap (timesShape r s) (timesShape a t) i=a*r*pairCap s t i:=by
    rw [scaled_pair]
    fin_cases i <;> simp [timesShape,pairCap,Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm]
  rw [sc,mul_assoc (a*r)] at le
  apply Nat.le_of_mul_le_mul_left _ ar
  simpa only [mass,Finset.sum_singleton] using le



open K1_14_2_2_4_3 (ordinaryIncl ordinary_contraction)
private theorem graph {f:Jet} (act:Active I) (du:dual I) (comp:chainCompatible P P I)
    (ir:Irreducible f) (dvd:f∣P) (z:f.natDegree=0) (sm:(ownShape f).B<K1.p)
    {a:ℕ} (pa:0<a) (h:orderOn I f a) : a*sectionDegree I 0 ≤ (ownShape f).B ∧ a*sectionDegree I 1 ≤ (ownShape f).U := by
  let e:=f.coeff 0
  have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z).symm
  have ei:Irreducible e:=by
    have hc:Irreducible (C e:Jet):=eq.symm ▸ ir
    refine ⟨fun hh=>hc.not_isUnit (hh.map C),?_⟩
    intro x y he
    exact (hc.isUnit_or_isUnit (show C e=C x*C y by rw [he,map_mul])).imp isUnit_C.mp isUnit_C.mp
  have he:ordinaryIncl e ∈ I := by rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact mem act du pa h
  have ep:0<e.natDegree:=by
    have hmem:e∈I.comap ordinaryIncl:=he
    have hn:I.comap ordinaryIncl ≠ ⊥:=fun hz=>ei.ne_zero (by simpa [hz] using hmem)
    obtain ⟨g,_,gp,hg⟩:=ordinary_contraction act hn
    rw [hg,Ideal.mem_span_singleton] at hmem
    exact gp.trans_le (natDegree_le_of_dvd hmem ei.ne_zero)
  have be:(ownShape f).B=e.natDegree:=by
    rw [←eq];exact K1_14_2_2_2_1.jetDegree_C e
  have bd:0<(ownShape f).B:=be.symm ▸ ep
  have jz:(ownShape f).J=0:=z
  obtain ⟨g,u,clr,hpair,_⟩:=K1_14_3R.ordinary_graph e ei ep (be ▸ sm)
  let t:Shape:={ownShape f with J:=1}
  have c1:RowCaps f t:=by
    intro v y hy
    obtain ⟨hb,hj,hu⟩:=own_caps f v y hy
    exact ⟨hb,hj.trans (show (ownShape f).J≤1 by omega),hu⟩
  have ed:C e ∣ P:=eq.symm ▸ dvd
  have hx:=comp e ei ep ed ed he g u clr
  have hx1:orderOn I (K1_14_3R.chainCutter g) 1:=by
    refine ⟨1,act.prime.one_notMem,?_⟩
    rw [one_mul,pow_one];exact Ideal.mem_sup_left hx
  have ct:=K1_14_3R.chainCutter_caps_of_dvd ir.ne_zero c1 (by exact le_rfl) (dvd_of_eq eq) clr
  rw [eq] at hpair
  have done (i:Fin 4):=pair i act du hpair (own_J_le_B ir.ne_zero) (show t.J≤t.B from bd)
    (own_caps f) ct pa (Nat.zero_lt_succ 0) h hx1
  have x:=done 0
  have y:=done 1
  change a*1*sectionDegree I 0 ≤ (ownShape f).B*1+t.B*(ownShape f).J-(ownShape f).J*1 at x
  change a*1*sectionDegree I 1 ≤ (ownShape f).U*1+t.U*(ownShape f).J at y
  simpa only [jz,mul_one,mul_zero,add_zero,Nat.sub_zero] using And.intro x y

private theorem price (s:Shape) (jb:b.J≤b.B) :
    pairCap s b 0=s.B*b.J+(b.B-b.J)*s.J := by
  change s.B*b.J+b.B*s.J-s.J*b.J=_
  rw [Nat.sub_mul,mul_comm s.J b.J,Nat.add_sub_assoc (Nat.mul_le_mul_right _ jb)]

structure Weight where
  x : ℕ
  y : ℕ
  z : ℕ
def amount (w:Weight) (I:Ideal Ambient):ℕ:=
  w.x*sectionDegree I 0+w.y*sectionDegree I 1+w.z*sectionDegree I 2
def volume (w:Weight) (s b:Shape):ℕ:=
  s.B*(w.x*b.J+w.z*b.U)+s.J*(w.x*(b.B-b.J)+w.y*b.U)+s.U*(w.y*b.J+w.z*b.B)

theorem bill (w:Weight) (act:Active I) (du:dual I) (cop:K1_14_3_2.ProperPair P Q)
    (js:s.J≤s.B) (jt:t.J≤t.B) (cs:RowCaps P s) (ct:RowCaps Q t)
    {a r:ℕ} (pa:0<a) (pr:0<r) (hp:orderOn I P a) (hq:orderOn I Q r) :
    a*r*amount w I ≤ volume w s t:=by
  have hh (i : Fin 4):=pair i act du cop js jt cs ct pa pr hp hq
  have h:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left w.x (hh 0))
    (Nat.mul_le_mul_left w.y (hh 1))) (Nat.mul_le_mul_left w.z (hh 2))
  rw [price s jt] at h
  simp [pairCap] at h
  unfold amount volume
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))

private theorem ordinary (w:Weight) (act:Active I) (du:dual I) (comp:chainCompatible P P I)
    {f:Jet} (ir:Irreducible f) (dvd:f∣P) (z:f.natDegree=0) (sm:(ownShape f).B<K1.p)
    {a:ℕ} (pa:0<a) (h:orderOn I f a) {r N zmax:ℕ} (pr:0<r)
    (hz:sectionDegree I 2 ≤ zmax) (gap:N < amount w I) (pp: w.z*zmax < N)
    (cx:w.x*(r*N)≤(w.x*b.J+w.z*b.U)*(N-w.z*zmax))
    (cy:w.y*(r*N)≤(w.y*b.J+w.z*b.B)*(N-w.z*zmax)) :
    r*N*a<volume w (ownShape f) b:=by
  obtain ⟨gx,gy⟩:=graph act du comp ir dvd z sm pa h
  have amt : N-w.z*zmax < w.x*sectionDegree I 0 + w.y*sectionDegree I 1:=by
    unfold amount at gap
    have := Nat.mul_le_mul_left w.z hz
    omega
  have lt:=Nat.mul_lt_mul_of_pos_left amt (Nat.mul_pos pa (Nat.mul_pos pr (by omega : 0 < N)))
  apply Nat.lt_of_mul_lt_mul_right (a:=N-w.z*zmax)
  calc
    _ = a*(r*N)*(N-w.z*zmax) := by ring
    _ < _ :=lt
    _ = (a*sectionDegree I 0)*(w.x*(r*N))+(a*sectionDegree I 1)*(w.y*(r*N)):=by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul gx cx) (Nat.mul_le_mul gy cy)
    _ ≤ _ := by
      unfold volume
      rw [←mul_assoc,←mul_assoc,←add_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_add_right _ _) _)

theorem envelope (w:Weight) (act:Active I) (du:dual I)
    (nz:P≠0) (cap:RowCaps P s)
    (A:FixedPart P s) (clean:¬fixedOn A.equation I)
    (compat:chainCompatible P P I)
    (m n r N zmax:ℕ) (h1:0<m) (h2:m<K1.p) (h3:0<r) (hn:0<n)
    (os:orderOn I P m)
    (sm:s.B<K1.p) (jt:t.J≤t.B) (jb:b.J≤b.B)
    (fit:volume w s b ≤ m*r*N)
    (hz:sectionDegree I 2 ≤ zmax) (pp: w.z*zmax < N)
    (cx:w.x*(r*N)≤(w.x*b.J+w.z*b.U)*(N-w.z*zmax))
    (cy:w.y*(r*N)≤(w.y*b.J+w.z*b.B)*(N-w.z*zmax))
    (hbench:∀ f:Jet, Irreducible f → f∣P → UsesSeed f → 0<f.natDegree →
      ∃ c:ℕ, 0<c ∧ ∃ U:Jet, ¬f∣U ∧ RowCaps U (timesShape c t) ∧ orderOn I U (c*n))
    (haux: ∀ f:Jet, Irreducible f → f∣P → UsesSeed f → 0<f.natDegree →
      n*N < volume w (ownShape f) t → ∃ (e:ℕ) (U:Jet), 0<e ∧ ¬f∣U ∧ RowCaps U b ∧ orderOn I U e ∧
       (e=r ∨ volume w (ownShape f) b ≤ e*N)) :
    amount w I ≤ N := by
  by_contra! h
  let _ := act.prime
  let : UniqueFactorizationMonoid Seeds := MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let : UniqueFactorizationMonoid Equation := Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let : UniqueFactorizationMonoid Jet := Polynomial.uniqueFactorizationMonoid (D:=Equation)
  let unit:=r*N
  let size (f:Jet):=volume w (ownShape f) b
  have one (f:Jet) (ir:Irreducible f) (dvd:f∣P) (a:ℕ) (pa:0<a)
      (hf:orderOn I f a) : unit*a < size f:=by
    have onf := mem act du pa hf
    by_cases hz':f.natDegree=0
    · have sm':(ownShape f).B<K1.p:=
        ((caps_iff _ _).mp (divisor_caps nz cap dvd) 0).trans_lt sm
      exact ordinary w act du compat ir dvd hz' sm' pa hf h3 hz h pp cx cy
    have uses:UsesSeed f:=by
      by_contra no
      obtain ⟨g,hg⟩:=K1_14_3R.fixed_of_no_seed f no
      rw [A.factorization] at dvd
      rcases ir.prime.dvd_or_dvd dvd with dl | dr
      · exact clean (I.mem_of_dvd (map_dvd toJet dl) onf)
      · rw [←hg] at ir dr
        exact A.stripped g ir dr
    have hp:=Nat.pos_of_ne_zero hz'
    obtain ⟨c,hc,Q,dq,ct,ot⟩:=hbench f ir dvd uses hp
    have fix:=bill w act du (irreducible_cut ir dq) (own_J_le_B ir.ne_zero) (Nat.mul_le_mul_left c jt)
      (own_caps f) ct pa (Nat.mul_pos hc hn) hf ot
    have heq : volume w (ownShape f) (timesShape c t) = c*volume w (ownShape f) t:=by
      unfold volume timesShape
      dsimp
      rw [← Nat.mul_sub]
      ring
    rw [heq,mul_left_comm a c n, mul_assoc c] at fix
    have fix:=Nat.le_of_mul_le_mul_left fix hc
    have eq1:n*N<volume w (ownShape f) t:=
      (Nat.mul_lt_mul_of_pos_left h hn).trans_le
        ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left n pa)).trans fix)
    obtain ⟨e,U,pe,nu,cu,hu,last⟩:=haux f ir dvd uses hp eq1
    have pay := bill w act du (irreducible_cut ir nu) (own_J_le_B ir.ne_zero) jb (own_caps f) cu pa pe hf hu
    rcases last with rfl | done
    · unfold unit
      rw [mul_comm (_*N) a, ←mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos pa pe)).trans_le pay
    · have hsmall := Nat.mul_lt_mul_of_pos_left h pe
      have lift : e * amount w I ≤ a * e * amount w I :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left e pa)
      exact False.elim (hsmall.not_ge (lift.trans (pay.trans done)))

  have all (D:Jet) (dvd:D∣P) (n:ℕ) (le:n ≤ m) (test:orderOn I D n)
      (pos:0<n) : unit*n < size D:=by
    induction D using UniqueFactorizationMonoid.induction_on_prime generalizing n with
    | h₁ => exact False.elim (nz (zero_dvd_iff.mp dvd))
    | h₂ v hu =>
      exact False.elim (act.prime.ne_top (Ideal.eq_top_of_isUnit_mem _ (mem act du pos test) (hu.map toJet)))
    | h₃ D f nd pf ih =>
      have fd:f∣P:=(dvd_mul_right _ _).trans dvd
      have qd:D∣P:=(dvd_mul_left _ _).trans dvd
      obtain ⟨a,b',eq,hf,hq⟩:=distribute act du f D n (le.trans_lt h2) test
      have ha:0<a → unit*a < size f:=fun h => one f pf.irreducible fd a h hf
      have hb:0<b' → unit*b' < size D:=fun h => ih qd b' (by omega) hq h
      have add:size (f*D)=size f+size D:=by
        unfold size
        simp only [volume,ownShape,factorDegree_add pf.ne_zero nd]
        ring
      rw [add,←eq,mul_add]
      by_cases hz:a=0
      · rw [hz,mul_zero,zero_add]
        exact (hb (by omega)).trans_le (Nat.le_add_left _ _)
      by_cases hw:b'=0
      · rw [hw,mul_zero,add_zero]
        exact (ha (by omega)).trans_le (Nat.le_add_right _ _)
      exact Nat.add_lt_add (ha (by omega)) (hb (by omega))
  have hd:=all P (dvd_refl P) m le_rfl os h1
  have smp:size P ≤ volume w s b:=by
    unfold size volume
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ ((caps_iff _ _).mp cap 0))
      (Nat.mul_le_mul_right _ ((caps_iff _ _).mp cap 1)))
      (Nat.mul_le_mul_right _ ((caps_iff _ _).mp cap 2))
  have contra:=hd.trans_le (smp.trans fit)
  unfold unit at contra
  rw [mul_comm (r*N) m,←mul_assoc] at contra
  exact lt_irrefl _ contra

end
end Aux114

end MergedPrice114

section MergedTree114

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
namespace Aux114
open K1_14 (Shape Jet)
open K1_14_2 (UsesSeed Ambient)
open K1_14_2_2 (RowCaps orderOn)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open P1_7_4_1 (ownShape)
open Polynomial
noncomputable section

/-- A slice of positive multidegrees. An upper coordinate of zero has no constraint. -/
structure Box where
  x : ℕ
  y : ℕ
  z : ℕ
def Below (L : Box) (s : Shape) : Prop := L.x ≤ s.B ∧ L.y ≤ s.J ∧ L.z ≤ s.U
def Above (H : Box) (s : Shape) : Prop :=
  (H.x=0 ∨ s.B≤H.x) ∧ (H.y=0 ∨ s.J≤H.y) ∧ (H.z=0 ∨ s.U≤H.z)
def full (H : Box) := decide (0 < H.x ∧ 0 < H.y ∧ 0 < H.z)
def shape (H : Box) : Shape := ⟨0,H.x,H.y,H.z⟩
structure Ticket where
  x : ℕ
  y : ℕ
  z : ℕ
  k : ℕ
def Ticket.b (q:Ticket) : Box := ⟨q.x,q.y,q.z⟩
def fits (q:Ticket) (L:Box) := decide (q.x ≤ L.x ∧ q.y ≤ L.y ∧ q.z ≤ L.z)
structure Rule where
  w : Weight
  n : ℕ
  t : Shape
  b : Shape
  r : ℕ
  N : ℕ
inductive Tree where
  | dead
  | pay (q:Ticket)
  | splitX (k:ℕ) (u v:Tree)
  | splitY (k:ℕ) (u v:Tree)
  | splitZ (k:ℕ) (u v:Tree)

def test (R:Rule) (L H:Box) : Tree → Bool
  | .dead => (H.x != 0 && H.x < L.y) ||
      (full H && volume R.w (shape H) R.t ≤ R.n*R.N)
  | .pay q => fits q L && (q.k=R.r ||
      (full H && volume R.w (shape H) R.b ≤ q.k*R.N))
  | .splitX k u v => test R L {H with x:=k} u && test R {L with x:=k+1} H v
  | .splitY k u v => test R L {H with y:=k} u && test R {L with y:=k+1} H v
  | .splitZ k u v => test R L {H with z:=k} u && test R {L with z:=k+1} H v
def all (P:Ticket→Prop) : Tree → Prop
  | .dead => True
  | .pay q => P q
  | .splitX _ u v | .splitY _ u v | .splitZ _ u v => all P u ∧ all P v
theorem up {s:Shape} {H:Box} (hit:Above H s) (hf:full H=true) (w:Weight) (b:Shape) :
    volume w s b ≤ volume w (shape H) b :=by
  simp only [Above] at hit
  simp only [full,decide_eq_true_eq] at hf
  unfold volume shape
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_right _ (by dsimp;omega)) (Nat.mul_le_mul_right _ (by dsimp;omega)))
    (Nat.mul_le_mul_right _ (by dsimp;omega))

theorem inside {R:Rule} {s:Shape} (big:R.n*R.N<volume R.w s R.t) (js:s.J≤s.B)
    {P:Ticket→Prop} (tr:Tree) {L H:Box}
    (ll:Below L s) (hh:Above H s) (ok:test R L H tr = true) (cert:all P tr) :
    ∃ q:Ticket, P q ∧ Below q.b s ∧ (q.k=R.r ∨ volume R.w s R.b ≤ q.k*R.N) :=by
  induction tr generalizing L H with
  | dead =>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at ok
    rcases ok with h|h
    · simp only [Below,Above] at ll hh;omega
    · exact False.elim (big.not_ge ((up hh h.1 _ _).trans h.2))
  | pay q =>
    simp only [test,fits,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    refine ⟨q,cert,?_,ok.2.imp_right fun h=>(up hh h.1 _ _).trans h.2⟩
    simp only [Below,Ticket.b] at ll ⊢
    omega
  | splitX k u v iu iv =>
    simp only [test,Bool.and_eq_true] at ok
    rw [all] at cert
    by_cases h:s.B≤k
    · exact iu (H:={H with x:=k}) ll ⟨Or.inr h,hh.2⟩ ok.1 cert.1
    · exact iv (L:={L with x:=k+1}) ⟨Nat.lt_of_not_ge h,ll.2⟩ hh ok.2 cert.2
  | splitY k u v iu iv =>
    simp only [test,Bool.and_eq_true] at ok
    rw [all] at cert
    by_cases h:s.J≤k
    · exact iu (H:={H with y:=k}) ll ⟨hh.1,Or.inr h,hh.2.2⟩ ok.1 cert.1
    · exact iv (L:={L with y:=k+1}) ⟨ll.1,Nat.lt_of_not_ge h,ll.2.2⟩ hh ok.2 cert.2
  | splitZ k u v iu iv =>
    simp only [test,Bool.and_eq_true] at ok
    rw [all] at cert
    by_cases h:s.U≤k
    · exact iu (H:={H with z:=k}) ll ⟨hh.1,hh.2.1,Or.inr h⟩ ok.1 cert.1
    · exact iv (L:={L with z:=k+1}) ⟨ll.1,ll.2.1,Nat.lt_of_not_ge h⟩ hh ok.2 cert.2
def Verified (R:Rule) (I:Ideal Ambient) (q:Ticket) : Prop :=
  ∀ f:Jet, Irreducible f → UsesSeed f → Below q.b (ownShape f) → 0<q.k ∧
    ∃ U:Jet, ¬f∣U ∧ RowCaps U R.b ∧ orderOn I U q.k

def Ready (R:Rule) (I:Ideal Ambient) : Prop :=
  ∀ f:Jet, Irreducible f → UsesSeed f → 0<f.natDegree →
    R.n*R.N < volume R.w (ownShape f) R.t →
    ∃ (e:ℕ) (U:Jet), 0<e ∧ ¬f∣U ∧ RowCaps U R.b ∧ orderOn I U e ∧
       (e=R.r ∨ volume R.w (ownShape f) R.b ≤ e*R.N)

theorem ready {R:Rule} {I:Ideal Ambient} (tr:Tree)
    (ok:test R ⟨1,1,1⟩ ⟨0,0,0⟩ tr=true) (cert:all (Verified R I) tr) : Ready R I :=by
  intro f ir us sl big
  have js := P1_7_4_1.own_J_le_B ir.ne_zero
  have su:1≤seedDegree f:=by
    obtain ⟨j,i,u⟩:=us
    have v := (K1_14_2_2_2_1.seedDegree_le f _).1 le_rfl j i
    exact u.trans_le v
  obtain ⟨q,ver,ll,h⟩:=inside big js tr
    (L:=⟨1,1,1⟩) (H:=⟨0,0,0⟩) ⟨sl.trans_le js,sl,su⟩
    ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩ ok cert
  obtain ⟨pos,U,c,d,e⟩:=ver f ir us ll
  exact ⟨q.k,U,pos,c,d,e,h⟩
end
end Aux114

end MergedTree114
