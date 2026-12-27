import ProximityPrize.SubmissionBinaryLower.AstraGeometry73

/-!
# Classification of marked fibres

The local argument works in the rational function field in characteristic two.
The graph specialization uses the locator itself for the normalization, since
its order is ε at every marked point. All orders in the local argument are
integers. Only the final graph bounds use natural numbers.
-/

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Local73
open Polynomial Astra73
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
variable {F : Type*} [Field F] [CharP F 2] [PerfectRing F 2]
local notation "M" => FractionRing F[X]
local notation "∂" => rationalDerivative
variable {v : F}
variable {a b c u w p q r t z l : FractionRing (Polynomial F)}
variable {i j k : ℤ}

-- Keep zero in every lower bound. The project's integer ord is finite even on zero.
def Exact (v : F) (z : M) (i : ℤ) := z ≠ 0 ∧ ord v z = i
def Bound (v : F) (z : M) (i : ℤ) := z ≠ 0 → i ≤ ord v z

theorem Exact.cast (h : Exact v a i) (e : i = j) : Exact v a j := e ▸ h
theorem Exact.ge (h : Exact v a i) (e : j ≤ i) : Bound v a j := fun _ => h.2.symm ▸ e
theorem Bound.down (h : Bound v a i) (e : j ≤ i) : Bound v a j := fun n => e.trans (h n)
theorem Bound.step (h : Bound v a i) : Exact v a i ∨ Bound v a (i+1) := by
  by_cases n : a = 0
  · exact .inr (fun hn => (hn n).elim)
  have := h n
  by_cases e : ord v a = i
  · exact .inl ⟨n,e⟩
  exact .inr (fun _ => by omega)
theorem Exact.mul (h : Exact v a i) (g : Exact v b j) : Exact v (a*b) (i+j) :=
  ⟨mul_ne_zero h.1 g.1, by rw [ord_mul v h.1 g.1,h.2,g.2]⟩
theorem Exact.div (h : Exact v a i) (g : Exact v b j) : Exact v (a/b) (i-j) :=
  ⟨div_ne_zero h.1 g.1, by rw [ord_div v h.1 g.1,h.2,g.2]⟩
theorem Exact.cancel (h : Exact v (a*b) i) (g : Exact v a j) : Exact v b (i-j) := by
  have n := right_ne_zero_of_mul h.1
  have e := h.2
  rw [ord_mul v g.1 n,g.2] at e
  exact ⟨n,by omega⟩
theorem Exact.pow (h : Exact v a i) (n : ℕ) : Exact v (a^n) (n*i) :=
  ⟨pow_ne_zero _ h.1, by rw [ord_pow v h.1,h.2]⟩
theorem Bound.mul (h : Bound v a i) (g : Bound v b j) : Bound v (a*b) (i+j) := by
  intro n
  have an := left_ne_zero_of_mul n
  have bn := right_ne_zero_of_mul n
  rw [ord_mul v an bn]
  exact add_le_add (h an) (g bn)
theorem Bound.div (h : Bound v a i) (g : Exact v b j) : Bound v (a/b) (i-j) := by
  intro n
  have an : a ≠ 0 := fun e => n (by rw [e,zero_div])
  rw [ord_div v an g.1,g.2]
  have := h an; omega
theorem Bound.pow (h : Bound v a i) (n : ℕ) (pos : n ≠ 0 := by decide) :
    Bound v (a^n) (n*i) := by
  intro hn
  have an : a ≠ 0 := fun e => hn (by rw [e,zero_pow pos])
  rw [ord_pow v an]
  exact mul_le_mul_of_nonneg_left (h an) (by omega)
theorem Bound.add (h : Bound v a i) (g : Bound v b i) : Bound v (a+b) i := by
  by_cases an : a = 0
  · rwa [an,zero_add]
  by_cases bn : b = 0
  · rwa [bn,add_zero]
  exact fun n => (le_min (h an) (g bn)).trans (min_le_ord_add v an bn n)
theorem Exact.add (h : Exact v a i) (g : Bound v b j) (lt : i < j := by decide) :
    Exact v (a+b) i := by
  by_cases bn : b = 0
  · rwa [bn,add_zero]
  obtain ⟨n,e⟩ := ord_add_of_lt v h.1 bn (by rw [h.2]; exact lt.trans_le (g bn))
  exact ⟨n,e.trans h.2⟩
theorem Bound.der (h : Bound v a i) (e : j ≤ i - i%2 := by decide) : Bound v (∂ a) j := by
  intro d
  have an : a ≠ 0 := by
    intro z
    apply d
    rw [z]; simpa only [pow_two,zero_mul] using (rationalDerivative_square (0:M))
  have := rational_derivative_lower_order v an d
  have := h an
  omega
theorem Exact.der (h : Exact v a i) (e : i%2 = 1 := by decide) : Exact v (∂ a) (i-1) := by
  obtain ⟨n,d⟩ := rational_derivative_odd_order v h.1 (by rw [h.2,e])
  exact ⟨n,by rw [d,h.2]⟩
theorem Exact.even (h : Exact v a i) (e : ∂ a = 0) : i%2 = 0 := by
  by_contra hn
  exact (h.der (by omega)).1 e

theorem translate (a b c p u : M) :
    H a b c (p+u) = H a b c p + b*u^2 + a*u^4 := by
  have h4 : (p+u)^4 = p^4+u^4 := add_pow_char_pow p u 2 2
  rw [H,H,h4,CharTwo.add_sq]
  ring

theorem regular (ha : Exact v a i) (ia : i ≤ 1) (hb : Bound v b 0) (hc : Bound v c 0)
    (hh : Bound v (H a b c p) 0) : Bound v p 0 := by
  intro n
  by_contra! h
  have hp : Exact v p (ord v p) := ⟨n,rfl⟩
  have low := ((ha.mul (hp.pow 4)).add (hb.mul ((hp.pow 2).ge le_rfl)) (by omega)).add hc (by omega)
  have := hh low.1
  unfold H at this
  have := low.2
  omega

-- Both uses of (4) have the same polynomial part and a common shift.
theorem deep {u' z' : M} (h : Exact v (H a b c z) 4)
    (b0 : Exact v (∂ (b*u')) 0) (a0 : Bound v (∂ (a*u')) 0)
    (e : ∂ (u*H a b c z) = 0) (e' : ∂ (u'*H a b c z') = 0)
    (eq : u+u' = z+z') (dn : z+z' ≠ 0) (lo : Bound v (z+z') 1) :
    3 ≤ ord v (z+z') := by
  have plus : z'+(z+z') = z := by rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  have pu : u'+(z+z') = u := by rw [← eq,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  refine pair73 (A:=∂ (a*u')) dn h.1 b0.1 (lo dn) h.2 b0.2 (or_iff_not_imp_left.mpr a0) ?_
  have hpair := pair_equation _ rationalDerivative_add rationalDerivative_mul a b c z' u' (z+z')
    (by rw [plus,pu,e]) e'
  rw [plus] at hpair
  exact hpair

theorem normForm (a b l z : M) :
    H a b (a*l^4) z = b*z^2+a*(z^4+l^4) := by unfold H; ring

/-- The normalized coefficients, center shift and two unit derivatives. -/
structure Ordinary (v : F) (a b l t : M) : Prop where
  ar : Bound v a 0
  br : Bound v b 0
  bl : ∀ n : ℤ, Exact v b n → n ≤ 1
  bn : b ≠ 0
  ll : Exact v l 1
  tt : Exact v t 0
  ht : Exact v (H a b (a*l^4) t) 0
  ab : Exact v (∂ (a*b)) 0
  bt : Exact v (∂ (b*t)) 0

def Level (v : F) (z : M) (h : ℤ) (d : ℕ) :=
  (h = 0 ∧ d = 0) ∨ (h = 2 ∧ d = 1 ∧ Exact v z 1) ∨ (h = 4 ∧ d = 3 ∧ Bound v z 2)

theorem Ordinary.unit (o : Ordinary v a b l t) (hz : Bound v z 2) :
    Exact v (∂ (b*(z+t))) 0 := by
  rw [add_comm z,mul_add,rationalDerivative_add]
  exact o.bt.add ((o.br.mul hz).der (j:=2))

/-- The positive normalized heights are two and four. Equation (2) also covers z = 0. -/
theorem Ordinary.level (o : Ordinary v a b l t) (hz : Bound v z 0)
    (hh : Exact v (H a b (a*l^4) z) i)
    (e : ∂ ((z+t)*H a b (a*l^4) z) = 0) : ∃ d, Level v z i d := by
  by_cases zero : i = 0
  · exact ⟨0,.inl ⟨zero,rfl⟩⟩
  have hpos : Bound v (H a b (a*l^4) z) 1 := by
    have low : Bound v (H a b (a*l^4) z) 0 := by
      rw [normForm]
      exact (o.br.mul (hz.pow 2)).add (o.ar.mul ((hz.pow 4).add ((o.ll.pow 4).ge (by decide))))
    have := low hh.1
    have := hh.2
    exact hh.ge (by omega)
  have hu : Exact v (z+t) 0 := by
    rcases (hz.add (o.tt.ge le_rfl)).step with hu|hu
    · exact hu
    have he := translate a b (a*l^4) z (z+t)
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at he
    have high := (hpos.add ((o.br.mul (hu.pow 2)).down (j:=1) (by decide))).add
      ((o.ar.mul (hu.pow 4)).down (by decide))
    rw [← he] at high
    exact False.elim (by have := high o.ht.1; have := o.ht.2; omega)
  have pos : Bound v z 1 := by
    rcases hz.step with h|h
    · have eq := contact_expand _ rationalDerivative_mul a (z+t) (H a b (a*l^4) z)
      have dz : ∂ (a*(a*l^4)) = 0 := by
        rw [show a*(a*l^4)=(a*l^2)^2 by ring,rationalDerivative_square]
      rw [e,mul_zero,derivative_H (rationalDerivative (F:=F)) rationalDerivative_add rationalDerivative_mul,dz,add_zero] at eq
      have ex := hu.mul (o.ab.mul (h.pow 2))
      have sy := eq_neg_of_add_eq_zero_right eq.symm
      rw [CharTwo.neg_eq] at sy
      rw [sy] at ex
      have high := ((o.ar.mul (hu.ge le_rfl)).der (j:=0)).mul hpos
      have := high ex.1
      have := ex.2
      omega
    exact h
  have ev := (hu.mul hh).even e
  rw [normForm] at hh e
  rcases pos.step with h|h
  · have hb : Exact v b (ord v b) := ⟨o.bn,rfl⟩
    have lo := o.br o.bn
    have hi := o.bl _ hb
    have ex := (hb.mul (h.pow 2)).add (o.ar.mul (((h.pow 4).ge le_rfl).add
      ((o.ll.pow 4).ge le_rfl))) (by omega)
    have := ex.2.symm.trans hh.2
    exact ⟨1,.inr (.inl ⟨by omega,rfl,h⟩)⟩
  have eq := normalized_contact _ rationalDerivative_add rationalDerivative_mul a b (z+t) z l e
  have last : Exact v (z^4+l^4) 4 := by
    rw [add_comm]
    exact (o.ll.pow 4).add (h.pow 4)
  have val := congrArg (ord v) eq
  rw [((o.unit h).mul hh).2,((o.ab.mul hu).mul last).2] at val
  exact ⟨3,.inr (.inr ⟨by omega,rfl,h⟩)⟩

/-- Unscaled data. The parameter w is the product of the locator and terminal root. -/
structure Native (v : F) (a b c p q r w t : M) (α ε : ℤ) : Prop where
  av : Exact v a α
  bv : Exact v b (ord v b)
  br : ε ≤ ord v b
  cap : ord v b ≤ 1
  cr : Bound v c 0
  pr : Bound v p 0
  hv : Exact v (H a b c t) (α+3*ε)
  vr : Bound v t 0
  ww : Exact v w (ε+1)
  qp : ∂ (a*b) = q^2
  pp : ∂ (a*c) = p^2
  sy : a*r^2+b*p^2+c*q^2 = 0
  det : p^2+q*r = w^2

variable {s : FractionRing (Polynomial F)}
/-- The two order-four factors in (3) fix the height of every exceptional miss. -/
theorem Native.miss (n : Native v a b c p q r w t 1 1) (hq : Bound v q 2)
    (hu : Exact v (s+t) 0) (hh : Exact v (H a b c s) i)
    (e : ∂ ((s+t)*H a b c s) = 0) :
    i = 4 ∧ Bound v ((s+t)^2+b/a) 1 := by
  let d := s+t
  have hb : Exact v b 1 := n.bv.cast (le_antisymm n.cap n.br)
  have he : H a b c s = H a b c t + (b+a*d^2)*d^2 := by
    have eq := translate a b c t (s+t)
    rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero] at eq
    rw [eq]; unfold d; ring
  have high : Bound v (b+a*d^2) 2 := by
    rcases ((hb.ge le_rfl).add ((n.av.mul (hu.pow 2)).ge (by decide : (1:ℤ) ≤ 1+2*0))).step with h|h
    · have ex := (h.mul (hu.pow 2)).add (n.hv.ge le_rfl)
      rw [he,add_comm] at hh
      have := hh.2.symm.trans ex.2
      have := (hu.mul (show Exact v (H a b c s) i by rw [he,add_comm]; exact hh)).even e
      omega
    exact h
  have residue : Bound v (d^2+b/a) 1 := by
    rw [show d^2+b/a = (b+a*d^2)/a by field_simp [n.av.1]; ring]
    exact high.div n.av
  refine ⟨?_,residue⟩
  let J := q^2*t^2+p^2
  have je : Exact v J 4 := by
    have h := (n.av.mul n.hv).der
    rw [derivative_H (rationalDerivative (F:=F)) rationalDerivative_add rationalDerivative_mul,n.qp,n.pp] at h
    exact h
  have det : (p^2)^2+q^2*r^2 = w^4 := by
    rw [← mul_pow,← CharTwo.add_sq,n.det]; ring
  have eq := exceptional_div a b c t (q^2) (p^2) (r^2) w n.av.1 n.sy det
  dsimp only at eq
  have rhs := (n.ww.pow 4).add ((((hq.pow 2).pow 2).mul (n.hv.ge le_rfl)).div n.av)
  rw [← eq] at rhs
  have corr : Exact v (J+q^2*b/a) 4 := rhs.cancel je
  have hs : Exact v ((q*s+p)^2) 4 := by
    have ex := corr.add ((hq.pow 2).mul residue)
    have id : J+q^2*b/a+q^2*(d^2+b/a) = (q*s+p)^2 := by
      unfold J d
      rw [CharTwo.add_sq,CharTwo.add_sq,mul_pow,mul_div_assoc]
      grind
    rw [id] at ex
    exact ex
  have val := congrArg (ord v) (contact _ rationalDerivative_add rationalDerivative_mul
    a b c s t q p n.qp n.pp e)
  rw [(hs.mul hu).2,(hh.mul (n.av.mul hu).der).2] at val
  omega

theorem Native.hit (n : Native v a b c p q r w t 1 1)
    (hu : Bound v (s+t) 1) (hh : Exact v (H a b c s) i) :
    (i = 3 ∧ Exact v (s+t) 1) ∨ (i = 4 ∧ Bound v (s+t) 2) := by
  have hb : Exact v b 1 := n.bv.cast (le_antisymm n.cap n.br)
  have eq := translate a b c t (s+t)
  rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero] at eq
  rw [eq] at hh
  rcases hu.step with h|h
  · rw [add_comm (H a b c t)] at hh
    have ex := ((hb.mul (h.pow 2)).add (n.hv.ge le_rfl)).add ((n.av.mul (h.pow 4)).ge le_rfl)
    exact .inl ⟨hh.2.symm.trans ex.2,h⟩
  have ex := (n.hv.add ((hb.ge le_rfl).mul (h.pow 2))).add ((n.av.ge le_rfl).mul (h.pow 4))
  exact .inr ⟨hh.2.symm.trans ex.2,h⟩

variable {n : FractionRing (Polynomial F)}
def shift (p q n s : M) := (s+p/q)/n

theorem shiftSum (p q n s t : M) : shift p q n s + shift p q n t = (s+t)/n := by
  unfold shift
  rw [← add_div,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]

/-- Center at p/q and remove three powers of the locator. -/
theorem Native.scale (d : Native v a b c p q r w t 0 k)
    (hq : Exact v q 0) (hn : Exact v n k) (s : M) :
    H (a*n) (b/n) (a*n*(w/q/n)^4) (shift p q n s) = H a b c s / n^3 := by
  have hc := center a b c p q r w 1 hq.1 d.sy (by rw [mul_one,d.det])
  rw [mul_one] at hc
  have eq := translate a b c (p/q) (s+p/q)
  rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero,hc] at eq
  rw [eq,H,shift]
  field_simp [hn.1,hq.1]
  ring

theorem Native.ordinary (d : Native v a b c p q r w t 0 k)
    (hk : k = 0 ∨ k = 1) (hq : Exact v q 0) (hn : Exact v n k)
    (db : Exact v (∂ (b*(t+p/q))) (2*k)) :
    Ordinary v (a*n) (b/n) (w/q/n) (shift p q n t) := by
  have ha := d.av.mul hn
  have hb := d.bv.div hn
  have hl : Exact v (w/q/n) 1 := ((d.ww.div hq).div hn).cast (by omega)
  have ht : Exact v (H (a*n) (b/n) (a*n*(w/q/n)^4) (shift p q n t)) 0 := by
    rw [d.scale hq hn]
    exact (d.hv.div (hn.pow 3)).cast (by omega)
  have lo := d.br
  have cap := d.cap
  have br := hb.ge (j:=0) (by omega)
  have ar := ha.ge (j:=0) (by omega)
  have tr := regular ha (by omega) br (ar.mul ((hl.pow 4).ge (j:=0) (by decide))) (ht.ge le_rfl)
  refine ⟨ar,br,?_,hb.1,hl,?_,ht,?_,?_⟩
  · intro j e
    have := hb.2.symm.trans e.2
    omega
  · rcases tr.step with h|h
    · exact h
    have hh := ht
    rw [normForm] at hh
    have pos := (br.mul (h.pow 2)).add ((ar.mul ((h.pow 4).add ((hl.pow 4).ge le_rfl))).down
      (by decide : (0:ℤ)+2*1 ≤ 0+4*1))
    have := pos hh.1
    have := hh.2
    omega
  · rw [show a*n*(b/n) = a*b by field_simp [hn.1],d.qp]
    exact hq.pow 2
  · rw [shift,show b/n*((t+p/q)/n) = b*(t+p/q)/n^2 by ring_nf]
    rw [rationalDerivative_div _ _ (pow_ne_zero _ hn.1),rationalDerivative_square,mul_zero,
        add_zero]
    exact ((db.mul (hn.pow 2)).div ((hn.pow 2).pow 2)).cast (by omega)

/-- Removing four powers from contact preserves its zero derivative. -/
theorem Native.normalize (d : Native v a b c p q r w t 0 k)
    (hq : Exact v q 0) (hn : Exact v n k)
    (o : Ordinary v (a*n) (b/n) (w/q/n) (shift p q n t))
    (hs : Bound v (s+t) k) (hh : Exact v (H a b c s) i)
    (e : ∂ ((s+t)*H a b c s) = 0) :
    let z := shift p q n s
    let h := H (a*n) (b/n) (a*n*(w/q/n)^4) z
    Bound v z 0 ∧ Exact v h (i-3*k) ∧ ∂ ((z+shift p q n t)*h) = 0 := by
  dsimp only
  rw [d.scale hq hn,shiftSum]
  refine ⟨?_,(hh.div (hn.pow 3)).cast (by omega),?_⟩
  · have lo := ((hs.div hn).down (j:=0) (by omega)).add (o.tt.ge le_rfl)
    rw [← shiftSum p q,add_assoc,CharTwo.add_self_eq_zero,add_zero] at lo
    exact lo
  · rw [div_mul_div_comm,show n*n^3=n^4 by ring,
        rationalDerivative_div _ _ (pow_ne_zero _ hn.1),rationalDerivative_fourth,e,
        zero_mul,mul_zero,zero_add,zero_div]

theorem Level.pos {d : ℕ} (h : Level v z i d) (hd : 0 < d) : Bound v z 1 := by
  rcases h with ⟨_,rfl⟩|⟨_,_,u⟩|⟨_,_,u⟩
  · omega
  · exact u.ge le_rfl
  · exact u.down (by decide)

theorem Level.high {d : ℕ} (h : Level v z i d) (hd : 1 < d) :
    i = 4 ∧ d = 3 ∧ Bound v z 2 := by
  rcases h with ⟨_,rfl⟩|⟨_,rfl,_⟩|h <;> first | exact h | omega

theorem Ordinary.pair {z' : M} {d d' : ℕ}
    (o : Ordinary v a b l t) (h : Level v z i d) (h' : Level v z' j d')
    (nz : z+z' ≠ 0) (hz : Bound v z 0) (hz' : Bound v z' 0)
    (hh : Exact v (H a b (a*l^4) z) i)
    (e : ∂ ((z+t)*H a b (a*l^4) z) = 0)
    (e' : ∂ ((z'+t)*H a b (a*l^4) z') = 0) :
    (min d d' : ℕ) ≤ ord v (z+z') := by
  have lo := (hz.add hz') nz
  by_cases pos : 0 < min d d'
  · have one := (h.pos (by omega)).add (h'.pos (by omega))
    by_cases hi : 1 < min d d'
    · obtain ⟨rfl,rfl,_⟩ := h.high (by omega)
      obtain ⟨rfl,rfl,hz2⟩ := h'.high (by omega)
      exact deep hh (o.unit hz2) ((o.ar.mul (hz'.add (o.tt.ge le_rfl))).der (j:=0))
        e e' (by rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]) nz one
    have := one nz
    omega
  omega

theorem Native.ordinaryMiss (d : Native v a b c p q r w t 0 1)
    (hu : Exact v (s+t) 0) : Exact v (H a b c s) 0 := by
  have eq := translate a b c t (s+t)
  rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero] at eq
  rw [eq,add_comm]
  exact (d.av.mul (hu.pow 4)).add ((d.hv.ge (j:=1) (by decide)).add
    ((d.bv.mul (hu.pow 2)).ge (by have := d.br; omega)))

theorem Native.excPair {s' : M} (d : Native v a b c p q r w t 1 1)
    (e : ∂ ((s+t)*H a b c s) = 0) (e' : ∂ ((s'+t)*H a b c s') = 0)
    (hh : Exact v (H a b c s) 4) (hu : Exact v (s'+t) 0)
    (hz : Bound v ((s+t)^2+b/a) 1) (hz' : Bound v ((s'+t)^2+b/a) 1)
    (nz : s+s' ≠ 0) : 3 ≤ ord v (s+s') := by
  have he : s+t+(s'+t) = s+s' := by rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
  have low := hz.add hz'
  rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,← CharTwo.add_sq,he] at low
  have hb : Exact v b 1 := d.bv.cast (le_antisymm d.cap d.br)
  apply deep hh (hb.mul hu).der ((d.av.mul hu).der.ge (by decide : (0:ℤ) ≤ 1+0-1)) e e' he nz
  intro _
  have := low (pow_ne_zero 2 nz)
  rw [ord_pow v nz] at this
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Local73

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Local73
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open B6407ExteriorNative (gj_derivative)
open B6407Prefix B6407Prefix.Sphere47 B6407Prefix.Lanes73
open AlphaTerminalLog6430 (NativeInputs)
open Fourth47 (fitsProjective47)
open Fourth47.Family47 (liftH liftC liftF Mi)
open Fourth47.Projective47 (zmap zapply)
open B6407Prefix.N47 (ι x y)
open Graph47 (hval getFit dif)
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000
attribute [local irreducible] Ndom
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "M" => FractionRing L[X]
local notation "ex₇" => extend ι
local notation "∂" => rationalDerivative
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q r₀ : K[X]} {R T : E}
variable {A : NativeAlphaData s p q R T}
variable {B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
variable {v : L} {kind : TerminalSiteKind} {m : ℤ}
variable {U : Finset K} {P S : K → K[X]} {r t u g : K[X]} {ix loss : ℕ}

abbrev lift73 : K[X] →+* M := (extend ι).comp planeMap
local notation "j₇" => lift73

theorem polyOrd (v : L) (p : K[X]) : ord v (j₇ p) = (Graph47.ord v p : ℤ) :=
  extended_polynomial_order v p

theorem polyReg (v : L) (p : K[X]) : Bound v (j₇ p) 0 :=
  fun _ => by rw [polyOrd]; omega

theorem vanish (v : L) (p : K[X]) : Bound v (j₇ p) 1 ↔ zmap v p = 0 := by
  by_cases n : p = 0
  · simp [n,Bound]
  have np : j₇ p ≠ 0 := Light54.nzL n
  rw [Bound,imp_iff_right np,polyOrd]
  have eq := rootMultiplicity_pos (x:=v) (Graph47.mapped n)
  change 1 ≤ ((p.map ι).rootMultiplicity v : ℤ) ↔ (p.map ι).IsRoot v
  rw [← eq]; omega

theorem unitAt {p : K[X]} (h : zmap v p ≠ 0) : Exact v (j₇ p) 0 :=
  ⟨Light54.nzL (by intro hp; rw [hp,map_zero] at h; contradiction),
   by rw [polyOrd,Graph47.ord_zero h]; rfl⟩

theorem liftDer (p : K[X]) : ∂ (j₇ p) = j₇ p.derivative := by
  change ∂ (ex₇ (planeMap p)) = _
  rw [rationalDerivative_extend,rationalDerivative_algebraMap]; rfl

theorem evalF (D : KerD45Data) (p : M) :
    Light54.form D.f0 p =
      j₇ (Mi D 0)+j₇ (Mi D 1)*p^2+j₇ (Mi D 2)*p^4+
      j₇ (D.gj 0).derivative*p+j₇ (D.gj 1).derivative*p^3+j₇ (D.gj 2).derivative*p^5 := by
  rw [Light54.form,D.f0_eq_sum,Fin.sum_univ_three]
  norm_num [Mi,gj_derivative,lift73]
  ring

def section73 (P S : K → K[X]) (t : K[X]) (i : K) := j₇ (P i)/j₇ (S i*t)
def height73 (D : KerD45Data) (z : M) :=
  Astra73.H (j₇ (D.gj 2)) (j₇ (D.gj 1)) (j₇ (D.gj 0)) z

structure Live (s : KerD45Syzygy D) (v : L) (z : M) (h : ℕ) : Prop where
  reg : Bound v z 0
  ht : Exact v (height73 D z) h
  eq : ∂ ((z+ex₇ (planeValue s))*height73 D z) = 0

/-- Pass from liftC and liftH to contact and height at a regular graph section. -/
theorem live (s : KerD45Syzygy D) (a : Graph47 D U P S r t u g ix loss)
    {i : K} (hi : i ∈ U) (hn : zmap v (S i*t) ≠ 0) :
    Live s v (section73 P S t i) (Graph47.ord v (hval D P S t i)) := by
  let z := section73 P S t i
  have qn := unitAt hn
  have dn := qn.1
  have he : j₇ (hval D P S t i) = j₇ (S i*t)^4 * height73 D z := by
    simp only [hval,liftH,map_add,map_mul j₇ _ (P i ^ 4),map_mul j₇ _ ((S i*t)^2),
      map_mul j₇ _ (P i ^ 2),map_mul j₇ _ ((S i*t)^4),map_pow,height73,Astra73.H,z,section73]
    field_simp
  have hn' : Exact v (j₇ (hval D P S t i)) (Graph47.ord v (hval D P S t i)) :=
    ⟨Light54.nzL (a.hn hi),polyOrd _ _⟩
  rw [he] at hn'
  refine ⟨(polyReg v _).div qn,(hn'.cancel (qn.pow 4)).cast (by omega),?_⟩
  have fe : j₇ (liftF D (P i) (S i*t)) = j₇ (S i*t)^5 * Light54.form D.f0 z := by
    rw [evalF]
    unfold z section73
    generalize hq : S i*t = Q at dn ⊢
    simp only [liftF,map_add,map_mul,map_pow]
    field_simp
  have ce := congrArg j₇ (a.graph i hi).1
  rw [liftC,map_add,map_mul,fe,map_mul j₇ _ (liftH D (P i) (S i*t)),show j₇ (liftH D (P i) (S i*t)) = _ from he,
      map_add,map_mul j₇ (P i).derivative _,map_mul j₇ (P i) _,map_zero] at ce
  have f1 : Light54.form D.f1 z = height73 D z := Light54.hform s z
  have ef : Light54.form D.f0 z = Light54.form D.f1 z * ∂ z := by
    rw [f1]
    have dz : ∂ z = (j₇ (P i).derivative*j₇ (S i*t)+j₇ (P i)*j₇ (S i*t).derivative) /
        j₇ (S i*t)^2 := by unfold z section73; rw [rationalDerivative_div _ _ dn,liftDer,liftDer]
    rw [dz]
    apply mul_left_cancel₀ (pow_ne_zero 6 dn)
    rw [show j₇ (S i*t)^6 * Light54.form D.f0 z =
      j₇ (S i*t)*(j₇ (S i*t)^5 * Light54.form D.f0 z) by ring,
      eq_neg_of_add_eq_zero_left ce,CharTwo.neg_eq]
    field_simp
  have contact := Light54.onform s ef
  change ∂ ((z+ex₇ (planeValue s))*height73 D z) = 0
  rw [add_comm,← f1,rationalDerivative_mul,contact,mul_comm (∂ _),CharTwo.add_self_eq_zero]

def Point (s : KerD45Syzygy D) (p q r : K[X]) (A : NativeAlphaData s p q R T)
    (v : L) (α ε : ℤ) := Native v (j₇ (D.gj 2)) (j₇ (D.gj 1)) (j₇ (D.gj 0))
      (j₇ p) (j₇ q) (j₇ r) (j₇ Ndom * ex₇ A.terminalK) (ex₇ (planeValue s)) α ε

theorem locatorN : j₇ Ndom ≠ 0 := by
  apply Light54.nzL
  intro z
  have h := B6407ExteriorNative.locator_degree
  rw [z,natDegree_zero] at h
  omega

theorem point (data : A.TerminalData B r₀) (input : NativeInputs A r₀)
    (site : TerminalSiteAt D v kind) (pr : TerminalPointRows kind (data.pointNumbers v m))
    (mark : Mark73 kind (data.pointNumbers v m)) (hk : kind.isNode = 0 ∨ kind.isNode = 1) :
    Point s p q r₀ A v (data.pointNumbers v m).leading kind.isNode := by
  let n := data.pointNumbers v m
  have hn : Exact v (j₇ Ndom) kind.isNode := ⟨locatorN,site.site_values.1⟩
  have ha : Exact v (j₇ (D.gj 2)) n.leading := ⟨Light54.nzL D.g2_ne_zero,rfl⟩
  have hb : ord v (j₇ (D.gj 1)) = n.middle+kind.isNode := by
    rw [← hn.2]; exact (sub_add_cancel _ _).symm
  have wh : Exact v (ex₇ A.terminalK) 1 :=
    ⟨(_root_.map_ne_zero _).mpr data.root_ne,mark.2.2.2.2.2⟩
  have hv : Exact v (height73 D (ex₇ (planeValue s))) (n.leading+3*kind.isNode) := by
    have e := Mark73.slope data site pr mark
    dsimp only at e
    rw [← Light54.hfV s,Light54.hform s] at e
    exact e
  have hl := pr.middle_lower
  have hf := pr.first_factor
  have hs := pr.first_source_simple
  have low := mark.1
  obtain ⟨_,_,_,_,fc,_,_,_,_,_,_,_,al,au,iff,_⟩ := mark.orders pr
  have hnr := pr.first_numerator_nonneg
  have m0 : kind.isNode = 1 → n.middle = 0 := by
    intro on
    have origin := pr.originY on
    dsimp only [n]
    split at origin <;> omega
  have cap : ord v (j₇ (D.gj 1)) ≤ 1 := by rw [hb]; dsimp only [n] at *; omega
  have qp : ∂ (j₇ (D.gj 2)*j₇ (D.gj 1)) = j₇ q^2 := Light54.wr 2 1 input.q2
  have pp : ∂ (j₇ (D.gj 2)*j₇ (D.gj 0)) = j₇ p^2 := Light54.wr 2 0 input.p2
  have rp : ∂ (j₇ (D.gj 1)*j₇ (D.gj 0)) = j₇ r₀^2 := Light54.wr 1 0 input.r2
  refine ⟨ha,⟨Light54.nzL input.bn,rfl⟩,?_,cap,polyReg _ _,polyReg _ _,hv,
    regular ha au (polyReg _ _) (polyReg _ _) (hv.ge (by dsimp only [n]; omega)),
    hn.mul wh,qp,pp,?_,?_⟩
  · rw [hb]; dsimp only [n]; omega
  · rw [← rp,← pp,← qp]
    exact Astra73.syzygy _ rationalDerivative_mul _ _ _
  · have eq := congrArg (extend ι) data.det
    unfold nativeDeterminantValue at eq
    rw [map_div₀,map_add,map_pow,map_mul,map_pow,map_pow] at eq
    rw [mul_pow,mul_comm (j₇ Ndom^2)]
    exact (div_eq_iff (pow_ne_zero 2 locatorN)).mp eq

/-- At an ordinary mark, dorder gives exactly twice the locator order. -/
theorem normalData (data : A.TerminalData B r₀) (input : NativeInputs A r₀)
    (site : TerminalSiteAt D v kind) (pr : TerminalPointRows kind (data.pointNumbers v m))
    (mark : Mark73 kind (data.pointNumbers v m)) (ha : (data.pointNumbers v m).leading = 0) :
    Exact v (j₇ q) 0 ∧ Exact v (∂ (j₇ (D.gj 1)*(ex₇ (planeValue s)+j₇ p/j₇ q)))
      (2*kind.isNode) := by
  obtain ⟨_,fd,_,_,_,_,_,_,co,_,_,_,_,_,iff,wr⟩ := mark.orders pr
  have f := iff.mp ha
  obtain ⟨dn,de⟩ := Light54.dorder data input.qn v
  let n := data.pointNumbers v m
  rw [site.site_values.1] at de
  change _ = 2*(kind.isNode+n.firstDirection-n.firstNumerator+n.crossOrder) at de
  dsimp only [n] at de
  rw [fd,f,co,add_zero,sub_zero,add_zero] at de
  rw [f,mul_zero] at wr
  exact ⟨⟨Light54.nzL input.qn,wr⟩,dn,de⟩

open B6401KerDOrders B6401ContactKerD in
theorem jetTwo {F : Type*} [Field F] [CharP F 2] {f : BiPoly F} {x y : F}
    (cap : f.natDegree ≤ 5) (tr : OrdinaryOrder (shiftBi x y f) 3) :
    (f.coeff 2).eval x + (f.coeff 3).eval x * y = 0 := by
  have eq := tr 0 2 (by decide)
  let yy : F[X][X] := C (C y)+Polynomial.X
  have two : yy^2 = C (C y)^2+Polynomial.X^2 := CharTwo.add_sq _ _
  have four : yy^4 = C (C y)^4+Polynomial.X^4 := add_pow_char_pow _ _ 2 2
  have three : yy^3 = (C (C y)^2+Polynomial.X^2)*yy := by rw [← two]; ring
  have five : yy^5 = (C (C y)^4+Polynomial.X^4)*yy := by rw [← four]; ring
  have ex := as_sum_range_C_mul_X_pow' f (n:=6) (by omega)
  rw [shiftBi,ex] at eq
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Polynomial.map_add,Polynomial.map_zero,
    Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,add_comp,
    zero_comp,mul_comp,C_comp,pow_comp,X_comp,← show yy = C (C y)+Polynomial.X from rfl,
    five,four,three,two,pow_one,pow_zero] at eq
  simp only [yy,mul_add,add_mul,← C_pow,coeff_add,coeff_zero,coeff_C_mul,coeff_mul_C,
    coeff_mul_X,coeff_X_pow,coeff_C,coe_compRingHom] at eq
  norm_num [coeff_one,coeff_zero_eq_eval_zero,eval_comp] at eq
  exact eq

-- The Y² coefficient of the shifted quintic is the residue of (b(V+y))'.
-- Its vanishing is enough even when the quartic vanishes on the whole fibre.
theorem gridV (s : KerD45Syzygy D) (ct : ChartNative47 D) (j : I) (two : D.k j = 2)
    (hb : Exact (x j) (j₇ (D.gj 1)) 1) (vr : Bound (x j) (ex₇ (planeValue s)) 0) :
    Bound (x j) (ex₇ (planeValue s)+j₇ (C (D.y j))) 1 := by
  have eq := jetTwo ct.fc (ct.two j two).2.1
  have a3 : D.f0.coeff 3 = (D.gj 1).derivative :=
    (D.f0_coeff_odd 1).trans (gj_derivative D 1).symm
  rw [N47.f,coeff_map,coeff_map,a3] at eq
  have h : Bound (x j) (j₇ (D.f0.coeff 2+(D.gj 1).derivative*C (D.y j))) 1 := by
    rw [vanish,zapply,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,eval_add,eval_mul,eval_C]
    exact eq
  rw [map_add,map_mul,← liftDer] at h
  have z : ∂ (j₇ (C (D.y j))) = 0 := by rw [liftDer,derivative_C,map_zero]
  have e := Light54.dform s (j₇ (C (D.y j)))
  unfold Light54.quad at e
  rw [rationalDerivative_mul,z,mul_zero,add_zero] at e
  have h' : Bound (x j) (∂ (j₇ (D.gj 1)*(ex₇ (planeValue s)+j₇ (C (D.y j))))) 1 :=
    e ▸ h
  rcases (vr.add (polyReg _ _)).step with hu|hu
  · have ex := (hb.mul hu).der
    have := h' ex.1
    have := ex.2
    omega
  exact hu

theorem atNode (j : I) (p : K[X]) :
    zmap (x j) p = ι (p.eval (BinaryIRSProfile.domain j)) := eval_map_apply ι _

theorem gridLive (a : Graph47 D U P S r t u g ix loss) {j : I} (two : D.k j = 2)
    {i : K} (hi : i ∈ U) : zmap (x j) (S i*t) ≠ 0 := by
  rw [atNode,eval_mul]
  exact (_root_.map_ne_zero_iff ι ι.injective).mpr
    (mul_ne_zero (grid_unit47 (a.base _ hi).2.2.1 j) (a.clear j two.ge))

theorem fit (a : Graph47 D U P S r t u g ix loss) {j : I} (two : D.k j = 2)
    {i : K} (hi : i ∈ U) (s : KerD45Syzygy D)
    (hv : Bound (x j) (ex₇ (planeValue s)+j₇ (C (D.y j))) 1)
    (vr : Bound (x j) (ex₇ (planeValue s)) 0) :
    (getFit D P S t i j = 1 ∧ Bound (x j) (section73 P S t i+ex₇ (planeValue s)) 1) ∨
    (getFit D P S t i j = 0 ∧ Exact (x j) (section73 P S t i+ex₇ (planeValue s)) 0) := by
  let z := section73 P S t i
  let c := j₇ (C (D.y j))
  let V := ex₇ (planeValue s)
  have hn := gridLive a two hi
  have un := unitAt hn
  have tr : Bound (x j) (z+V) 1 ↔ Bound (x j) (z+c) 1 := by
    change Bound (x j) (V+c) 1 at hv
    constructor
    · intro h
      simpa only [← add_assoc,add_assoc z V V,CharTwo.add_self_eq_zero,add_zero] using h.add hv
    · intro h
      rw [add_comm] at hv
      have u := h.add hv
      rw [← add_assoc,add_assoc z c c,CharTwo.add_self_eq_zero,add_zero] at u
      exact u
  have se : j₇ (P i+C (D.y j)*(S i*t)) = (z+c)*j₇ (S i*t) := by
    rw [map_add,map_mul j₇ (C _),add_mul]
    unfold z section73
    rw [div_mul_cancel₀ _ un.1]
  have test : Bound (x j) (z+c) 1 ↔
      (P i).eval (BinaryIRSProfile.domain j) = D.y j*(S i*t).eval (BinaryIRSProfile.domain j) := by
    have iff : Bound (x j) (z+c) 1 ↔ Bound (x j) (j₇ (P i+C (D.y j)*(S i*t))) 1 := by
      rw [se]
      constructor
      · intro h; exact h.mul (un.ge le_rfl)
      · intro h n
        have lo := h (mul_ne_zero n un.1)
        rw [ord_mul _ n un.1,un.2,add_zero] at lo
        exact lo
    rw [iff,vanish,atNode,(_root_.map_eq_zero_iff ι ι.injective),eval_add,eval_mul,eval_C,
      add_eq_zero_iff_eq_neg,CharTwo.neg_eq]
  have ht := a.clear j two.ge
  simp only [getFit,flag,fitsProjective47,Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases h : Bound (x j) (z+V) 1
  · rw [ite_eq_left (And.intro ht (test.mp (tr.mp h)))]
    exact .inl ⟨rfl,h⟩
  rw [ite_eq_right (fun e => h ((tr.trans test).mpr e.2))]
  exact .inr ⟨rfl,(((live s a hi hn).reg.add vr).step.resolve_right h)⟩

-- This is the order measured by the Taylor comparison in Graph47.match_bound.
theorem distance (a : Graph47 D U P S r t u g ix loss) {i j : K}
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (ni : zmap v (S i*t) ≠ 0) (nj : zmap v (S j*t) ≠ 0) :
    Exact v (section73 P S t i+section73 P S t j) (Graph47.ord v (dif P S i j)) := by
  rw [map_mul] at ni nj
  have si := unitAt (left_ne_zero_of_mul ni)
  have sj := unitAt (left_ne_zero_of_mul nj)
  have tt := unitAt (right_ne_zero_of_mul ni)
  have ex : Exact v (j₇ (dif P S i j)) (Graph47.ord v (dif P S i j)) :=
    ⟨Light54.nzL (a.dn hi hj ne),polyOrd _ _⟩
  have eq : section73 P S t i+section73 P S t j = j₇ (dif P S i j)/(j₇ (S i)*j₇ (S j)*j₇ t) := by
    simp only [section73,dif,map_add,map_mul]
    rw [← div_div,← div_div,← div_div]
    rw [← add_div,div_add_div _ _ si.1 sj.1,mul_comm (j₇ (S i)) (j₇ (P j))]
  rw [eq]
  exact (ex.div ((si.mul sj).mul tt)).cast (by omega)

/-- For either common clearing used in outside49 and at_grid, the graph order
is exactly the shared prefix length of the live Taylor words. -/
theorem taylor73 (a : Graph47 D U P S r t u g ix loss) {i j : K}
    (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j)
    (ni : zmap v (S i*t) ≠ 0) (nj : zmap v (S j*t) ≠ 0)
    {c z w : L[X]} (cn : c.eval v ≠ 0)
    (ez : z*(S i*t).map ι = c*(P i).map ι) (ew : w*(S j*t).map ι = c*(P j).map ι)
    (n : ℕ) :
    n ≤ Graph47.ord v (dif P S i j) ↔
      ∀ m < n, (taylor v z).coeff m = (taylor v w).coeff m := by
  let d := (S i).map ι * (S j).map ι * t.map ι
  have dv : ¬ IsRoot d v := by
    rw [map_mul] at ni nj
    unfold IsRoot d
    rw [eval_mul,eval_mul]
    exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul ni) (left_ne_zero_of_mul nj))
      (right_ne_zero_of_mul ni)
  have eq : c*(dif P S i j).map ι = (z-w)*d := by
    rw [dif,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
    rw [Polynomial.map_mul] at ez ew
    unfold d
    rw [CharTwo.sub_eq_add]
    linear_combination -(S j).map ι*ez-(S i).map ι*ew
  have nn := mul_ne_zero (show c ≠ 0 by intro h; simp [h] at cn) (Graph47.mapped (a.dn hi hj ne))
  have nw : (z-w)*d ≠ 0 := eq ▸ nn
  have val := congrArg (rootMultiplicity v) eq
  rw [rootMultiplicity_mul nn,rootMultiplicity_mul nw,rootMultiplicity_eq_zero dv,
    rootMultiplicity_eq_zero (show ¬ IsRoot c v from cn),zero_add,add_zero] at val
  rw [Graph47.ord,val,le_rootMultiplicity_iff (left_ne_zero_of_mul nw),← taylor_power_dvd,
    X_pow_dvd_iff,map_sub]
  simp only [coeff_sub,sub_eq_zero]

def Realized (D : KerD45Data) (U : Finset K) (P S : K → K[X]) (t : K[X])
    (v : L) (f : Fibre) (hit : K → ℕ) :=
  ∃ dep : K → ℕ, (∀ i ∈ U, State f (Graph47.ord v (hval D P S t i)) (hit i) (dep i)) ∧
    ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (f ≠ .exceptional ∨ hit i = hit j) →
      min (dep i) (dep j) ≤ Graph47.ord v (dif P S i j)

theorem stateOrd {z : M} {d h : ℕ} (e : ℕ) (he : e = 0 ∨ e = 1)
    (level : Level v z (h-3*(e:ℤ)) d) :
    State (if e = 0 then .outside else .ordinary) h e (d+e) := by
  rcases he with rfl|rfl <;> rcases level with ⟨eq,rfl⟩|⟨eq,rfl,_⟩|⟨eq,rfl,_⟩
  · rw [show h = 0 by omega]; exact .out0
  · rw [show h = 2 by omega]; exact .out2
  · rw [show h = 4 by omega]; exact .out4
  · rw [show h = 3 by omega]; exact .hit3
  · rw [show h = 5 by omega]; exact .hit5
  · rw [show h = 7 by omega]; exact .hit7

/-- Inactive sections need no comparison. For active pairs restore the stripped order ε. -/
theorem ordinaryDeck (a : Graph47 D U P S r t u g ix loss)
    {e : ℕ} (he : e = 0 ∨ e = 1) (hit : K → ℕ)
    (pt : Point s p q r₀ A v 0 e)
    (hn : Exact v (j₇ Ndom) e) (hq : Exact v (j₇ q) 0)
    (db : Exact v (∂ (j₇ (D.gj 1)*(ex₇ (planeValue s)+j₇ p/j₇ q))) (2*e))
    (gate : ∀ i ∈ U,
      State (if e = 0 then .outside else .ordinary) (Graph47.ord v (hval D P S t i)) (hit i) 0 ∨
      (hit i = e ∧ zmap v (S i*t) ≠ 0 ∧ Bound v (section73 P S t i+ex₇ (planeValue s)) e)) :
    Realized D U P S t v (if e = 0 then .outside else .ordinary) hit := by
  unfold Point at pt
  have o := pt.ordinary (by omega) hq hn db
  let z := fun i => shift (j₇ p) (j₇ q) (j₇ Ndom) (section73 P S t i)
  let ht := fun i => Graph47.ord v (hval D P S t i)
  have pick (i : K) (hi : i ∈ U) :
      ∃ d : ℕ, State (if e = 0 then .outside else .ordinary) (ht i) (hit i) d ∧
      (0 < d → zmap v (S i*t) ≠ 0 ∧ Bound v (section73 P S t i+ex₇ (planeValue s)) e ∧
        ∃ k : ℕ, d = k+e ∧ Level v (z i) (ht i-3*(e:ℤ)) k) := by
    rcases gate i hi with inactive|⟨h,un,b⟩
    · exact ⟨0,inactive,by omega⟩
    have li := live s a hi un
    obtain ⟨reg,hh,eq⟩ := pt.normalize hq hn o b li.ht li.eq
    obtain ⟨k,level⟩ := o.level reg hh eq
    rw [h]
    exact ⟨k+e,stateOrd e he level,fun _ => ⟨un,b,k,rfl,level⟩⟩
  choose! dep st liveAt using pick
  refine ⟨dep,st,?_⟩
  intro i hi j hj ne _
  by_cases pos : 0 < min (dep i) (dep j)
  · obtain ⟨ni,bi,di,ei,li⟩ := liveAt i hi (by omega)
    obtain ⟨nj,bj,dj,ej,lj⟩ := liveAt j hj (by omega)
    have pi := live s a hi ni
    have pj := live s a hj nj
    obtain ⟨ri,hi',ci⟩ := pt.normalize hq hn o bi pi.ht pi.eq
    obtain ⟨rj,_,cj⟩ := pt.normalize hq hn o bj pj.ht pj.eq
    have dist : Exact v (z i+z j) ((Graph47.ord v (dif P S i j):ℤ)-e) := by
      unfold z; rw [shiftSum]
      exact (distance a hi hj ne ni nj).div hn
    have low := o.pair li lj dist.1 ri rj hi' ci cj
    rw [dist.2] at low
    omega
  omega

theorem outside (a : Graph47 D U P S r t u g ix loss)
    (pt : Point s p q r₀ A v 0 0) (hp : Graph47.ord v (t^2*u) = 0)
    (hn : Exact v (j₇ Ndom) 0) (hq : Exact v (j₇ q) 0)
    (db : Exact v (∂ (j₇ (D.gj 1)*(ex₇ (planeValue s)+j₇ p/j₇ q))) 0) :
    Realized D U P S t v .outside (fun _ => 0) := by
  have tu : zmap v t ≠ 0 := by
    rw [Graph47.ord_add v (mul_ne_zero (pow_ne_zero 2 a.tn) a.un),
        Graph47.ord_pow v a.tn] at hp
    intro z
    have h := (vanish v t).mpr z (Light54.nzL a.tn)
    rw [polyOrd] at h
    omega
  apply ordinaryDeck (e:=0) a (.inl rfl) _ pt hn hq db
  intro i hi
  by_cases nz : zmap v (S i*t) = 0
  · rw [a.pole v tu i hi nz]; exact .inl .out0
  unfold Point at pt
  exact .inr ⟨rfl,nz,(live s a hi nz).reg.add pt.vr⟩

theorem ordinaryGrid (a : Graph47 D U P S r t u g ix loss)
    (ct : ChartNative47 D) (j : I) (two : D.k j = 2)
    (pt : Point s p q r₀ A (x j) 0 1)
    (hn : Exact (x j) (j₇ Ndom) 1) (hq : Exact (x j) (j₇ q) 0)
    (db : Exact (x j) (∂ (j₇ (D.gj 1)*(ex₇ (planeValue s)+j₇ p/j₇ q))) 2) :
    Realized D U P S t (x j) .ordinary (fun i => getFit D P S t i j) := by
  apply ordinaryDeck (e:=1) a (.inr rfl) _ pt hn hq db
  unfold Point at pt
  have hv := gridV s ct j two (pt.bv.cast (le_antisymm pt.cap pt.br)) pt.vr
  intro i hi
  have nz := gridLive a two hi
  rcases fit a two hi s hv pt.vr with ⟨h,b⟩|⟨h,u⟩
  · exact .inr ⟨h,nz,b⟩
  have e := (live s a hi nz).ht.2.symm.trans (pt.ordinaryMiss u).2
  rw [h,show Graph47.ord (x j) (hval D P S t i) = 0 by omega]
  exact .inl .miss

theorem exceptionalGrid (a : Graph47 D U P S r t u g ix loss)
    (ct : ChartNative47 D) (j : I) (two : D.k j = 2)
    (pt : Point s p q r₀ A (x j) 1 1) (hq : Bound (x j) (j₇ q) 2) :
    Realized D U P S t (x j) .exceptional (fun i => getFit D P S t i j) := by
  unfold Point at pt
  have hv := gridV s ct j two (pt.bv.cast (le_antisymm pt.cap pt.br)) pt.vr
  let hit := fun i => getFit D P S t i j
  let d := fun i => section73 P S t i+ex₇ (planeValue s)
  let ht := fun i => Graph47.ord (x j) (hval D P S t i)
  have pick (i : K) (hi : i ∈ U) :
      ∃ k : ℕ, State .exceptional (ht i) (hit i) k ∧
        ((hit i = 1 ∧ Bound (x j) (d i) k) ∨ (hit i = 0 ∧ k = 3 ∧ ht i = 4 ∧
          Exact (x j) (d i) 0 ∧ Bound (x j) ((d i)^2+j₇ (D.gj 1)/j₇ (D.gj 2)) 1)) := by
    have li := live s a hi (gridLive a two hi)
    rcases fit a two hi s hv pt.vr with ⟨h,b⟩|⟨h,u⟩
    · change hit i = 1 at h
      rcases pt.hit b li.ht with ⟨e,_⟩|⟨e,b'⟩
      · change (ht i:ℤ) = 3 at e
        exact ⟨1,by rw [h,show ht i = 3 by omega]; exact .exc3,.inl ⟨h,b⟩⟩
      change (ht i:ℤ) = 4 at e
      exact ⟨2,by rw [h,show ht i = 4 by omega]; exact .exc4,.inl ⟨h,b'⟩⟩
    obtain ⟨e,res⟩ := pt.miss hq u li.ht li.eq
    change (ht i:ℤ) = 4 at e
    change hit i = 0 at h
    exact ⟨3,by rw [h,show ht i = 4 by omega]; exact .other,.inr ⟨h,rfl,by omega,u,res⟩⟩
  choose! dep st prop using pick
  refine ⟨dep,st,?_⟩
  intro i hi k hk ne same
  have eq : hit i = hit k := same.resolve_left (by simp)
  have ni := gridLive a two hi
  have nk := gridLive a two hk
  have dist := distance a hi hk ne ni nk
  rcases prop i hi with ⟨wi,bi⟩|⟨wi,di,ei,_,ri⟩ <;>
    rcases prop k hk with ⟨wk,bk⟩|⟨wk,dk,_,uk,rk⟩
  · have low := (bi.down (j:=(min (dep i) (dep k):ℕ)) (by omega)).add (bk.down (by omega))
    unfold d at low
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at low
    have := low dist.1
    rw [dist.2] at this
    omega
  · omega
  · omega
  have li := live s a hi ni
  have lk := live s a hk nk
  have h4 := li.ht.cast (j:=4) (by change (ht i:ℤ) = 4; omega)
  have low := pt.excPair li.eq lk.eq h4 uk ri rk dist.1
  rw [dist.2] at low
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Local73

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47.Graph47
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open B6407NativePlace N47 Lanes73
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000
attribute [local irreducible] Ndom
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem classify73 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r₀ : K[X]) : FibreLaw73 A B r₀ := by
  intro data input v kind site m pr mark U P S r t u g ix loss a ct _ hp
  have re := marked_resultant73 data input site pr mark
  have hn : Local73.Exact v (Local73.lift73 Ndom) kind.isNode :=
    ⟨Local73.locatorN,site.site_values.1⟩
  by_cases on : ∃ j : I, v = x j
  · obtain ⟨j,rfl⟩ := on
    have two := mark.node site (j:=j) rfl
    have node : kind.isNode = 1 := site.site_values.1.symm.trans
      (square_polar_order_locator (x j) ⟨j,rfl⟩)
    have pt := Local73.point data input site pr mark (.inr node)
    rw [node] at hn pt re
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,lo,hi,iff,wr⟩ := mark.orders pr
    by_cases zero : (data.pointNumbers (x j) m).leading = 0
    · obtain ⟨hq,db⟩ := Local73.normalData data input site pr mark zero
      rw [node,mul_one] at db
      rw [zero] at pt
      obtain ⟨dep,st,pair⟩ := Local73.ordinaryGrid a ct j two pt hn hq db
      refine ⟨.ordinary,_,dep,y D j,.inr ⟨rfl,j,rfl,rfl,rfl⟩,?_,st,pair⟩
      change 19 ≤ _
      omega
    have one : (data.pointNumbers (x j) m).leading = 1 := by omega
    have qlo : Local73.Bound (x j) (Local73.lift73 q) 2 := by
      intro _
      change 2 ≤ (data.pointNumbers (x j) m).wronskianOrder
      have := pr.first_numerator_nonneg
      omega
    rw [one] at pt
    obtain ⟨dep,st,pair⟩ := Local73.exceptionalGrid a ct j two pt qlo
    refine ⟨.exceptional,_,dep,y D j,.inr ⟨rfl,j,rfl,rfl,rfl⟩,?_,st,pair⟩
    change 20 ≤ _
    omega
  have off : kind.isNode = 0 := site.site_values.1.symm.trans
    (square_polar_order_locator_exterior v on)
  have zero := Mark73.exterior data site pr mark input.qn input.q2 off
  obtain ⟨hq,db⟩ := Local73.normalData data input site pr mark zero
  have pt := Local73.point data input site pr mark (.inl off)
  rw [off,mul_zero] at db
  rw [off] at hn
  rw [zero,off] at pt re
  obtain ⟨dep,st,pair⟩ := Local73.outside a pt hp hn hq db
  refine ⟨.outside,(fun _ => 0),dep,0,.inl ⟨rfl,on,fun _ => rfl⟩,?_,st,pair⟩
  change 8 ≤ _
  omega

end
end ProximityPrize.SubmissionBinaryLower.B6407Prefix.Sphere47.Graph47
