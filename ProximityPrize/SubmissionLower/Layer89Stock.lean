import ProximityPrize.SubmissionLower.Layer89Bill
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Layer89
open Finset Polynomial
open K1_14 (Shape Jet Seeds FX Equation)
open K1_14_2 (Ambient toJet UsesSeed)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart fixedOn mass sectionDegree)
open K1_14_2_2R (chainCompatible)
open K1_14_3 (NoMovingCommon)
open P1_7_4_1 (factorDegree own_J_le_B own_caps irreducible_cut caps_iff factorDegree_add ownShape)
open K1_14_2_2_4 (pairCap)
open K1_14_2_2_2_1 (divisor_caps jetDegree seedDegree)
open scoped Classical
variable {I:Ideal Ambient} {P Q f:Jet} {s t b:Shape} {S:Finset (Ideal Ambient)} {k:Fin 4} {q:ℕ}
/-- A common divisor condition that is closed under adjoining a new prime. -/
structure Stock (P:Jet) where
  forced:Jet→Prop
  unit:forced 1
  join:∀ {G f:Jet},G∣P → f∣P → Irreducible f → ¬f∣G →
    forced G → forced f → forced (G*f)

def Stock.Below (bag:Stock P) (t:Shape) (k:Fin 4) (L:ℕ):Prop :=
  ∀ G:Jet,G∣P → bag.forced G → fee t k G ≤ L

theorem Stock.maximal (bag:Stock P) (nz:P≠0) :
    ∃ G:Jet,G∣P ∧ bag.forced G ∧
      ∀ f:Jet,Irreducible f→f∣P→0<jetDegree f→bag.forced f→f∣G:=by
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  let c (n:ℕ):Prop:=∃ G:Jet,G∣P ∧ bag.forced G ∧ jetDegree G=n
  let T:=(range (jetDegree P+1)).filter c
  have bound {G:Jet} (dv:G∣P) (z:bag.forced G):jetDegree G∈T:=by
    have le:jetDegree G≤jetDegree P:=(caps_iff ..).mp (divisor_caps nz (own_caps P) dv) 0
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),⟨G,dv,z,rfl⟩⟩
  have n:T.Nonempty:=⟨_,bound (one_dvd _) bag.unit⟩
  obtain ⟨G,dv,z,eq⟩:= (mem_filter.mp (max'_mem T n)).2
  refine ⟨G,dv,z,?_⟩
  intro f ir fd pos fo
  by_contra nf
  have gp:G*f∣P:=by
    obtain ⟨d,rfl⟩:=dv
    exact mul_dvd_mul_left G ((ir.prime.dvd_or_dvd fd).resolve_left nf)
  have le:=le_max' _ _ (bound gp (bag.join dv fd ir nf z fo))
  rw [←eq,K1_14_2_2_2_1.jetDegree_mul (ne_zero_of_dvd_ne_zero nz dv) ir.ne_zero] at le
  omega

variable {V:Jet→Prop} {m r:ℕ}

/-- The factor, numeric limits and helper bank are separate so a single
   stock can pay for many different projections. -/
structure Stage (S:Finset (Ideal Ambient)) (P:Jet) (t:Shape) : Prop where
  live:Live S
  narrow:t.J≤t.B
  compat:∀I∈S,chainCompatible P P I
  small:jetDegree P<K1.p
  seed:∀f:Jet,Irreducible f→f∣P→∀I∈S,toJet f∈I→UsesSeed f

def Stage.Pass (S:Finset (Ideal Ambient)) (t:Shape) (q:ℕ) (V:Jet→Prop) : Prop:=
  ∀Q:Jet,V Q→RowCaps Q t∧∀I∈S,orderOn I Q q

def Stage.Ordinary (P:Jet) (t:Shape) (q:ℕ) (V:Jet→Prop):Prop:=
  ∀f:Jet,Irreducible f→f∣P→UsesSeed f→0<jetDegree f→f.natDegree=0→
    (∀Q:Jet,V Q→f∣Q)→jetDegree f*q≤t.B∧seedDegree f*q≤t.U

def Stage.Test (P:Jet) (bag:Stock P) (V:Jet→Prop):Prop:=
  ∀f:Jet,Irreducible f→f∣P→UsesSeed f→0<f.natDegree→(∀Q:Jet,V Q→f∣Q)→bag.forced f

theorem ordinary_pos (act:Active I) (ir:Irreducible f) (on:toJet f∈I) :
    0<jetDegree f:=by
  have h:=own_J_le_B ir.ne_zero
  by_cases z:0<f.natDegree
  · exact z.trans_le h
  have z':f.natDegree=0:=by omega
  let e:=f.coeff 0
  have eq:(C e:Jet)=f:=(eq_C_of_natDegree_eq_zero z').symm
  have he:K1_14_2_2_4_3.ordinaryIncl e ∈ I := by
    rw [K1_14_2_2_4_3.ordinaryIncl_apply,eq];exact on
  have hn:I.comap K1_14_2_2_4_3.ordinaryIncl ≠ ⊥:=by
    intro hz
    have mem:e∈I.comap K1_14_2_2_4_3.ordinaryIncl:=he
    have ep:e=0:=by simpa [hz] using mem
    exact ir.ne_zero (by rw [←eq,ep,map_zero])
  obtain ⟨g,_,gp,hg⟩:=K1_14_2_2_4_3.ordinary_contraction act hn
  have mem:e∈I.comap K1_14_2_2_4_3.ordinaryIncl:=he
  rw [hg,Ideal.mem_span_singleton] at mem
  rw [←eq,K1_14_2_2_2_1.jetDegree_C]
  exact gp.trans_le (natDegree_le_of_dvd mem (fun hz=>ir.ne_zero (by rw [←eq,hz,map_zero])))
theorem Stage.test_paid (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t q V) (ord:Ordinary P t q V)
    (ir:Irreducible f) (dvd:f∣P) (hit:∃I∈S,toJet f∈I) (neg:¬Paid S t k q f):
    UsesSeed f∧0<f.natDegree∧∀Q:Jet,V Q→f∣Q:=by
  obtain ⟨I,hi,on⟩:=hit
  obtain ⟨act,du⟩:=st.live I hi
  have us:=st.seed f ir dvd I hi on
  have jd:=ordinary_pos act ir on
  have all:∀Q:Jet,V Q→f∣Q:=by
    intro Q v
    by_contra nf
    exact neg (paid_of_cut st.live st.narrow ir nf (test Q v).1 pos (fun I hi _=>(test Q v).2 I hi))
  refine ⟨us,?_,all⟩
  by_contra! hz
  have z:=Nat.eq_zero_of_le_zero hz
  obtain ⟨hb,hu⟩:=ord f ir dvd us jd z all
  have ls:(ownShape f).B<K1.p:=
    Nat.lt_of_le_of_lt ((caps_iff ..).mp (divisor_caps nz (own_caps P) dvd) 0) st.small
  exact neg (paid_chain st.live st.compat ir dvd z ls small hb hu)

theorem Stage.first (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t q V) (ord:Ordinary P t q V)
    (base:∀ f:Jet,Irreducible f→f∣P→UsesSeed f→0<f.natDegree→∃Q:Jet,V Q∧¬f∣Q):
    ∀I∈S, AllPaid S t k P I q:=by
  intro I hi f ir dvd on
  by_contra neg
  obtain ⟨us,hp,all⟩:=st.test_paid nz pos small test ord ir dvd ⟨I,hi,on⟩ neg
  obtain ⟨Q,hQ,nQ⟩:=base f ir dvd us hp
  exact nQ (all Q hQ)

theorem Stage.step (st:Stage S P t) (nz:P≠0) (pos:0<q) (small:q≤t.J)
    (test:Pass S t q V) (ord:Ordinary P t q V)
    {bag:Stock P} (src:Test P bag V) {L:ℕ} (limit:bag.Below t k L):
    Bound S P t k q L:=by
  obtain ⟨G,dv,fg,maxi⟩:=bag.maximal nz
  refine ⟨G,dv,limit G dv fg,?_⟩
  intro I hi fail
  unfold AllPaid at fail
  push Not at fail
  obtain ⟨f,ir,dvd,on,neg⟩:=fail
  obtain ⟨us,hp,all⟩:=st.test_paid nz pos small test ord ir dvd ⟨I,hi,on⟩ neg
  have fd:=maxi f ir dvd (ordinary_pos (st.live I hi).1 ir on) (src f ir dvd us hp all)
  exact I.mem_of_dvd (map_dvd toJet fd) on

theorem makeStage (liv:Live S) (jt:t.J≤t.B) (nz:P≠0) (cap:RowCaps P s)
    (sm:s.B<K1.p) (clean:FixedPart P s) (hcl:∀I∈S,¬fixedOn clean.equation I)
    (comp:∀I∈S,chainCompatible P P I):Stage S P t:=by
  refine ⟨liv,jt,comp,lt_of_le_of_lt ((caps_iff ..).mp cap 0) sm,?_⟩
  let :UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
  let :UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
  let :UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
  intro f ir dvd I hi on
  by_contra hf
  obtain ⟨g,hg⟩:=K1_14_3R.fixed_of_no_seed f hf
  rw [clean.factorization] at dvd
  rcases ir.prime.dvd_or_dvd dvd with dl | dr
  · exact hcl I hi (I.mem_of_dvd (map_dvd toJet dl) on)
  · rw [←hg] at ir dr
    exact clean.stripped g ir dr

end Layer89
end
