import ProximityPrize.SubmissionLower.EntryNarrowScan
import ProximityPrize.SubmissionLower.EntryNarrowWall
import ProximityPrize.SubmissionLower.EntryShortLicense
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 50000

noncomputable section
namespace Aster71.Contact.Entry
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open ProximityPrize.Benchmark Aster71.Raw Aster71.Layers Aster71.Tests Aster71.Swell
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {ρ : K →+* k}
  {F H G J D : Form k} {b u n m p q r t A U l d : ℕ} {f : Family} {T : Finset K}
  {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f
open JointSeed.Ordinary
namespace Trail

open Auto
variable {s : Cell} {σ : ℚ} {g : MidConcrete k f (fieldJet E ρ f)}
  {N P z : ℕ} {ds : List Move}

def Room (s : Cell) (n p q : ℕ) (ds : List Move) : Prop :=
  s.a ≤ 292 ∧ s.w ≤ 128 ∧ s.price ≤ 1000000 ∧ p*s.a+q*s.w ≤ s.room ∧
  enough s.a s.w p q ∧ consume s n p q 3 1 ds = true

instance : Decidable (Room s n p q ds) := by unfold Room; infer_instance

theorem Board.endgame (w : Board s ρ f E g D σ)
    (hi : Auto.StripLicense s.a s.w s.b s.u P p q 15)
    (lo : Auto.ShortLicense s.a s.w s.b s.u P p q)
    (hP : s.price+P=1000000)
    (check : Room s n p q ds)
    (elim : ∀ G H : Form k, Selected k f jets (Raw.rest f jets D) G H s.a s.w p q →
      3 ∈ (toE H).vars → H.totalDegree ≤ 150 → 0 < n →
      ∀ i j : ℕ, i ≤ n → j*1000000000000 ≤ (locus jets (Raw.rest f jets D) H).card →
        MidPair.Duet.Proof s.b s.u i H.totalDegree (Raw.index H) j → False) :
    False := by
  obtain ⟨ha,hu,hc,hm,he,hcheck⟩ := check
  obtain ⟨I,L,hd,hL⟩ := w.residual
  have hn : I ≠ 0 := fun h => w.paid.nonzero (by rw [h,zero_dvd_iff] at hd;exact hd)
  have hf : (hits f jets D).card + mixture p q s.a s.w < f.labels.card := by
    have h := w.free
    unfold mixture;omega
  obtain ⟨G,H,a⟩ := hL.after hd g hn ha hf
  have hz : σ * 1000000 ≤ (↑(1000000-P:ℕ))*midLongSum := by
    rw [show 1000000-P=s.price by omega]
    exact w.credit
  obtain ⟨hact,ht⟩ := low a w.paid w.deg w.wt hz ha hu he hi
  have ready := a.ready ha hu hact
  have hp : Lower p q H.totalDegree (Raw.index H) <
      (locus jets (Raw.rest f jets D) H).card := by
    have h := a.pay
    unfold Lower;unfold mixture at h;omega
  by_cases hb : H.totalDegree ≤ (if Raw.index H ≤ 5 then 47 else 40)
  · have h₀ := w.highest a hact (by split at hb <;> omega) (by omega)
    rcases checked ds hcheck H.totalDegree (Raw.index H) ready.low ht
        a.inc.index_le hb _ hp h₀ with h | ⟨h₁,h₂,i,j,h₃,h₄,h₅⟩
    · exact w.paid_low a ha hu hc hact h
    exact elim G H a hact h₂ h₁ i j h₃ h₄ h₅
  have hD : ∀ x ∈ locus jets (Raw.rest f jets D) H, eval (jets x) (toE D) ≠ 0 :=
    fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2
  exact lo.deny w.paid ready a.degree a.weight (by split at hb <;> omega)
    ready.low (by omega) w.deg w.wt hD hz hp

theorem done (hi : Auto.StripLicense s.a s.w s.b s.u P p q 15)
    (lo : Auto.ShortLicense s.a s.w s.b s.u P p q)
    (ds : List Move) (hc : s.price+P=1000000 ∧ Room s 0 p q ds) : Closed s := by
  intro E _ _ _ k _ _ _ _ ρ f g D σ w
  exact w.endgame hi lo hc.1 hc.2 (fun _ _ _ _ _ hn => (Nat.lt_irrefl 0 hn).elim)

def Rejected (b u n N : ℕ) : Prop :=
  ∀ {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
    {k : Type} [Field k] [CharP k 2130706433] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] {ρ : K →+* k} {f : Family}
    {D₀ : Polynomial k} {S₀ : Aster71.Banner.Axis k} {F J H : Form k},
    MidConcrete k f (fieldJet E ρ f) → Fits f 132125 →
    JetTrace ρ f D₀ S₀ → 981 ≤ D₀.natDegree → D₀.natDegree ≤ 1042 →
    (∀ R H : Form k, MidPrimeCase f (fieldJet E ρ f) R H → False) →
    f.labels.card=264940000000000000 → RawSeed ρ f F → Leading ρ f E J H 2069 →
    H.totalDegree=b → Raw.index H=u → H.totalDegree ≤ 150 → Raw.index H ≤ 65 →
    (H ∣ F ∨ Eligible H.totalDegree (Raw.index H)) →
    (∀ G L : Form k, Leading ρ f E G L 2069 → L.totalDegree ≤ 150 →
      Raw.index L ≤ 65 → Eligible L.totalDegree (Raw.index L) →
      (hits f (fieldJet E ρ f) L).card ≤ (hits f (fieldJet E ρ f) H).card) →
    n*1000000000000 < (hits f (fieldJet E ρ f) H).card →
    (hits f (fieldJet E ρ f) H).card ≤ N*1000000000000 → False

def startCell (b u A U P N : ℕ) : Cell := ⟨b,u,A,U,1000000-P,N,264939-N⟩

def Prepared (b u A U n N P p q z : ℕ) (ds : List Move) : Prop :=
  P ≤ 1000000 ∧ N ≤ 264939 ∧
    Pay 1 b b u 0 0 (1000000-P) n 0 (n*(b-1)) z ∧
    Room (startCell b u A U P N) n p q ds

instance : Decidable (Prepared b u A U n N P p q z ds) := by unfold Prepared; infer_instance

theorem start (pass : PeakSource b u (n*1000000000000) A U)
    (hi : StripLicense A U b u P p q 15)
    (lo : ShortLicense A U b u P p q)
    (z : ℕ) (ds : List Move) (hc : Prepared b u A U n N P p q z ds) :
    Rejected b u n N := by
  intro E _ _ _ k _ _ _ _ ρ f D₀ S₀ F J H g fit τ hlo hhi stock count raw h he hu hb ht hs hmax hn hN
  subst b u
  obtain ⟨hP,hcap,hpay,hroom⟩ := hc
  obtain ⟨I,L,hd,hL⟩ := pass.opening g fit τ hlo hhi raw h hb hs hn
  have hready : ReadyFactor k f (fieldJet E ρ f) (MvPolynomial.map (algebraMap (Polynomial k) E) H)
      H.totalDegree (Raw.index H) (hits f (fieldJet E ρ f) H) :=
    ⟨h.incidence,h.active,h.degree,h.weight,h.box,h.access g le_rfl hb ht⟩
  have hb₀ : 0 < H.totalDegree := by have := h.incidence.index_le;have := h.positive;omega
  have hcard : payVolume H.totalDegree (Raw.index H) n 0 (n*(H.totalDegree-1)) ≤
      (hits f (fieldJet E ρ f) H).card := by
    unfold payVolume
    rw [Nat.mul_sub,Nat.mul_one,Nat.zero_mul,Nat.add_zero,
      Nat.sub_sub_self (by simpa using Nat.mul_le_mul_left n hb₀)]
    exact hn.le
  obtain ⟨σ,hcost,hcredit⟩ := hpay.extra (b:=H.totalDegree) le_rfl le_rfl
  have hw := Bundle.empty.append (g:=g) hready (by simp) hpay.2.1 hcard hcost
  rw [one_mul,zero_add] at hw
  let a := startCell H.totalDegree (Raw.index H) A U P N
  have board : Board a ρ f E g H σ := by
    refine ⟨fit,⟨D₀,S₀,τ,hlo,hhi⟩,stock,?_,⟨I,L,hd,hL⟩,hw,hcredit,le_rfl,le_rfl,?_⟩
    · exact fun G L hG h₁ h₂ h₃ => (hmax G L hG h₁ h₂ h₃).trans hN
    simp only [a,startCell];omega
  exact board.endgame hi lo (by change 1000000-P+P=1000000;omega) hroom
    (fun _ _ a hact hr _ _ _ h₁ h₂ h₃ =>
      a.pair g fit τ hlo hhi h hact hb hr ((Nat.mul_le_mul_right _ h₁).trans hn.le) h₂ h₃)

end Trail
end Aster71.Contact.Entry
end
