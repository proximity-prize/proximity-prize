import ProximityPrize.SubmissionLower.AxisSchedule92

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Research6966.AxisWitness89.Ray90
open Finset Polynomial Module
open K1_14 (Shape Equation L Jet FX Seeds)
open K1_14_1 (PoleData CRTLift)
open K1_14_3 (SeedField SeedClosure Surface Parent ProjectedProduct OnSeedFibre OrderAt fibreRow)
open PadeNativeQuotient (Native axis axis_le axis_mul)
open KoalaRect (axisDegree axisDegree_le_iff axisDegree_mul axisDegree_pow)
open scoped Classical
variable {parents:Finset Surface} {H F : Equation} {P Q : Jet} {G:Pade.Row SeedField} {i k t:ℕ}
open K1_14_2_2_2_1 (jetDegree jetDegree_le jetDegree_mul jetDegree_C)
open KoalaRect (rectPower rectEvaluated)


def Admissible (c n x y w:ℕ) : Prop := ∀ e, e≤w → Covered c n e x y → False

def Outer92 (c n t E sm :ℕ) : Prop :=
  ∀ x y v w:ℕ, x≤y → t≤x+y → E≤v+w → (sm=0 ∨ y≤sm) →
    Admissible c n x y w → Admissible c n y x v → False

def Panel92 (v:List (ℕ×ℕ)) (d w:ℕ) : Prop :=
  ∃ r∈v, d≤r.1 ∧ w<r.2

def fits92 (v:List (ℕ×ℕ)) (t E:ℕ) : Bool :=
  v.all (fun r=> v.all (fun u=>
    Nat.ble (r.1+u.1+1) t || Nat.ble (r.2+u.2) (E+1)))

theorem pair92 {v:List (ℕ×ℕ)} {x y w u t E:ℕ} (a:Panel92 v x w)
    (b:Panel92 v y u) (lo:t≤x+y) (hi:E≤w+u) (ok:fits92 v t E=true) : False := by
  obtain ⟨r,rr,hx,hw⟩:=a
  obtain ⟨p,pp,hy,hu⟩:=b
  simp only [fits92,List.all_eq_true,Bool.or_eq_true,Nat.ble_eq] at ok
  have:=ok r rr p pp
  omega

theorem clip92 {c n x y u:ℕ} (ad:Admissible c n x y u) (e:ℕ) (co:Covered c n e x y) :
    u<e := by
  by_contra ng
  exact ad _ (by omega) co
private theorem seed_axis90 (H:Equation) :
    K1_14_4.seedDegree H ≤ axisDegree H 0 + axisDegree H 1 := by
  unfold K1_14_4.seedDegree axisDegree MvPolynomial.totalDegree
  refine Finset.sup_le fun e he => ?_
  have h0 : e 0 ≤ (K1_14_4.seedView H).degreeOf 0 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have h1 : e 1 ≤ (K1_14_4.seedView H).degreeOf 1 :=
    (MvPolynomial.degreeOf_le_iff.mp le_rfl) e he
  have hsum : (e.sum fun _ k => k) = e 0 + e 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  omega


theorem pay92 {h:ℕ} (lo:2401≤h) (hi:h≤2703) {D:PoleData h}
    (Crt:CRTLift D) (word:K1.I→L)
    (geo:∀ q∈parents,Parent q)
    (pass:∀ q∈parents,TerminalBanks.Pass Crt word 179497 envelope q)
    (gp:G.primitive) (N:Native G)
    (wh:NativeWitnessBank.witnessed N parents H)
    (t:ℕ) {c need n e sm:ℕ}
    (gd:G.graphDegree=c) (cp:0<c) (nf:26≤n) (nc:2*c≤n)
    (de:n≤H.natDegree) (az:e≤K1_14_4.seedDegree H) (lt:need≤t)
    (menu:Outer92 c n need e sm)
    (small:sm=0 ∨ K1_14_2_2_2_1.seedDegree N.poly≤sm) :
    K1_14_2_2_2_1.seedDegree N.poly < t := by
  by_contra ht
  have large:need≤axis N.poly 0+axis N.poly 1:=
    lt.trans ((Nat.le_of_not_gt ht).trans (Axis88.seedDegree_le_axis_sum N.poly))
  have cap (i:Fin 2) : sm=0 ∨ axis N.poly i≤sm :=
    small.imp_right (fun hs=>(MvPolynomial.degreeOf_le_totalDegree _ _).trans hs)
  have length:=az.trans (seed_axis90 H)
  have a:Admissible c n (axis N.poly 0) (axis N.poly 1) (axisDegree H 1) :=
    fun _ e => spend lo hi Crt word geo pass gp wh de e gd cp nf nc
  have b:Admissible c n (axis N.poly 1) (axis N.poly 0) (axisDegree H 0) :=
    fun _ e => Mirror.spend lo hi Crt word geo pass gp wh de e gd cp nf nc
  rcases Nat.le_total (axis N.poly 0) (axis N.poly 1) with le|le
  · exact menu _ _ _ _ le large length (cap 1) a b
  · exact menu _ _ _ _ le (by omega) (by omega) (cap 0) b a

end Research6966.AxisWitness89.Ray90
end
