import ProximityPrize.SubmissionLower.Protocol6980
import ProximityPrize.SubmissionLower.Port80_03
import ProximityPrize.SubmissionLower.Port80_15

/-!
Positive heights at agreement 179633. The list and the four counts are hypotheses.
The numerical inputs are from r2wholek01, PROOF §§1, 6–7, LOW and HIGH.
The direction transport and interval joins adapt our RankBridge6979 and Reprice6979.
The generic P1 families and counting infrastructure come from SinatrasC and
earlier contributors to the public 69.78 lower foundation (26c6d07).
-/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace Koala6980.Rise07
open ProximityPrize.Benchmark
open Part03 (WindowBound)

abbrev listFee:ℕ:=56975027576757
abbrev markRoom:ℕ:=274923753083818330
abbrev rankCost:ℕ:=72335352742478
abbrev cheapCap:ℕ:=250000000000000000

theorem profile :
    Protocol.A = 179633 ∧ P1.blockLength - Protocol.A = 82511 ∧
    P1.blockLength + (P1.k - 1) - 2 * Protocol.A = 33949 ∧
    Protocol.A - P1.k + P1.p * 33949 = rankCost ∧
    markRoom + listFee = Protocol.countBudget:=by
  decide +kernel

/-- The exceptional set of regular_book costs at most (p+1)s + deg U + 1.
Since s + deg U ≤ H there is no separate node charge. Include the rank loss once. -/
def fee (h:ℕ):ℕ:=
  2130706433 * ((33949 - h) / 2) + 33949 + 1 + rankCost

theorem paper_fee (h:ℕ) :
    fee h + 262144 =
      2130706433 * ((33949 - h) / 2) + 33949 + 262144 + 1 + rankCost:=by
  unfold fee
  omega

/-- Least uniform fee under the two degree inequalities alone. The extremal
pair here is numerical and makes no existence assertion about models. -/
theorem fee_exact {h:ℕ} (hh:h ≤ 33949) (C:ℕ) :
    fee h ≤ C ↔
      ∀ s m:ℕ,h + 2 * s ≤ 33949 → m + s ≤ 33949 →
        (2130706433 + 1) * s + m + 1 + rankCost ≤ C:=by
  constructor
  · intro bound s m hs hm
    have half:s ≤ (33949 - h) / 2:=by omega
    have mul:=Nat.mul_le_mul_left 2130706433 half
    rw [Nat.add_mul,one_mul]
    unfold fee at bound
    omega
  · intro bound
    let s:= (33949 - h) / 2
    have hs:h + 2 * s ≤ 33949:=by
      dsimp only [s]
      omega
    have best:=bound s (33949 - s) hs (by omega)
    rw [Nat.add_mul,one_mul] at best
    change 2130706433 * s + 33949 + 1 + rankCost ≤ C
    omega

theorem fee_anti:Antitone fee:=by
  intro i j hij
  have half: (33949 - j) / 2 ≤ (33949 - i) / 2:=
    Nat.div_le_div_right (Nat.sub_le_sub_left hij 33949)
  have mul:=Nat.mul_le_mul_left 2130706433 half
  unfold fee
  omega

/-- The fee is evaluated at the model's own signed height on a positive interval. -/
def Paid (lo hi:ℤ) (cap:ℕ):Prop:=
  ∀ (u:P1.Words) (D:Finset P1.I) (M:P1.ModelAt 33949 u D) (Δ:Finset P1.K),
    P1.FamilyAt 179633 M Δ → lo ≤ M.overhead → M.overhead ≤ hi →
      Δ.card + fee M.overhead.toNat ≤ cap

theorem Paid.of_window {a:ℕ} {b:ℤ} {x:ℕ} (count:WindowBound a b x) :
    Paid a b (x + fee a):=by
  intro u D M Δ F lo hi
  exact Nat.add_le_add (count u D M Δ F lo hi) (fee_anti (by omega:a ≤ M.overhead.toNat))

theorem Paid.join {a b c:ℤ} {x y:ℕ}
    (left:Paid a b x) (right:Paid (b + 1) c y):Paid a c (max x y):=by
  intro u D M Δ F lo hi
  by_cases cut:M.overhead ≤ b
  · exact (left u D M Δ F lo cut).trans (le_max_left ..)
  · exact (right u D M Δ F (by omega) hi).trans (le_max_right ..)

def peak (a b c d:ℕ):ℕ:=
  max (max (a + fee 1) (b + fee 2414)) (max (c + fee 2734) (d + fee 33600))

theorem four_fees {a b c d:ℕ}
    (low:WindowBound 1 2413 a) (middle:WindowBound 2414 2733 b)
    (upper:WindowBound 2734 33599 c) (last:WindowBound 33600 33949 d) :
    Paid 1 33949 (peak a b c d):=
  Paid.join
    (Paid.join (Paid.of_window (a:=1) low) (Paid.of_window (a:=2414) middle))
    (Paid.join (Paid.of_window (a:=2734) upper) (Paid.of_window (a:=33600) last))

/-- Exact simultaneous tests on the four constant family ceilings.
Use z = 0 for regular_book or z = 262144 to retain the paper's node charge. -/
theorem fee_tests (z a b c d:ℕ) :
    peak a b c d + z ≤ markRoom ↔
      a + z ≤ 274815251120048160 ∧ b + z ≤ 274817822882712791 ∧
      c + z ≤ 274818163795742071 ∧ d + z ≤ 274851046988122560:=by
  have splitFee (x y:ℕ):max x y + z ≤ markRoom ↔
      x + z ≤ markRoom ∧ y + z ≤ markRoom:=by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  simp only [peak,splitFee,show fee 1 = 108501963770170 by decide +kernel,
    show fee 2414 = 105930201105539 by decide +kernel,
    show fee 2734 = 105589288076259 by decide +kernel,
    show fee 33600 = 72706095695770 by decide +kernel]
  unfold markRoom
  omega

/-- The two paper peaks with the extra node charge and the corresponding
slack after using the sharper fee. All totals include the scalar list. -/
theorem totals :
    let original:=peak 271852541517341706 270486871503960833 233309551063208219 340913036209
    let revised:=peak 256030841261640056 263081042296594562 233309551063208219 340913036209
    original + 262144 + listFee = 272018018508950777 ∧
    revised + 262144 + listFee = 263243947525539002 ∧
    original + listFee + 2962709602706454 = Protocol.countBudget ∧
    revised + listFee + 11736780586118229 = Protocol.countBudget:=by
  decide +kernel

/-- Keep the same deleted set, both contents, the pencil and the node identities. -/
noncomputable def transport {u:P1.Words} {D:Finset P1.I}
    (F:Part15.Direction u D):Part03.Direction u D:=
  ⟨F.den,F.U,F.V,F.A,F.out,F.den_nodes,F.U_ne,F.V_ne,F.U_dvd,
    F.coprime,F.phase,F.degrees_eq,F.primitive,F.height,F.out_degree,F.nodes⟩

/-- Take the exceptional set once. Normalization identifies its amplitude
degree with the one in the family, so the price uses this family's overhead. -/
theorem pay_direction {cap:ℕ} (list:CJ0.ScalarList 179633 listFee)
    (cover:Paid 1 33949 cap) {u:P1.Words} {D:Finset P1.I}
    (F:Part03.Direction u D) {Γ N:Finset P1.K}
    (loss:Γ.card ≤ N.card + rankCost)
    (bad: ∀ γ ∈ N,∃ m:P1.BadMarkAt 179633 u γ,Disjoint m.support D) :
    Γ.card ≤ max cheapCap cap:=by
  classical
  obtain ⟨B,sub,size,reg⟩:=Part03.regular_book F N
  have total:Γ.card ≤ (N \ B).card + B.card + rankCost:=
    loss.trans_eq (congrArg (fun n:ℕ => n + rankCost)
      (Finset.card_sdiff_add_card_eq_card sub).symm)
  have ht:F.U.natDegree + F.s + D.card ≤ 33949:=F.height
  change B.card ≤ (2130706433 + 1) * F.s + F.U.natDegree + 1 at size
  have cheap (small: (N \ B).card ≤ listFee):Γ.card ≤ max cheapCap cap:=by
    have bound:B.card ≤ 2130706433 * 33949 + 33949 + 1:=by
      rw [Nat.add_mul,one_mul] at size
      omega
    have pay:=total.trans (Nat.add_le_add_right (Nat.add_le_add small bound) rankCost)
    have enough:listFee + (2130706433 * 33949 + 33949 + 1) + rankCost ≤ cheapCap:=by
      decide +kernel
    exact (pay.trans enough).trans (le_max_left ..)
  by_cases many:1 < (N \ B).card
  · have existsMark (g: ↥(N \ B)) :
        ∃ m:P1.BadMarkAt 179633 u g.val,Disjoint m.support D:=
      bad g.val (Finset.mem_sdiff.mp g.property).1
    choose m avoid using existsMark
    obtain ⟨M,fam,hs,_,_⟩:=Part03.normalize F (N \ B) reg m avoid many
    by_cases hz:M.overhead ≤ 0
    · exact cheap (Part03.anchored_list_count list M (N \ B) fam hz)
    have hm:M.E.natDegree + P1.amplitudeDegree M.A₀ M.A₁ ≤ 33949:=M.height_bound
    rw [hs] at hm
    have room:M.overhead + 2 * (F.s:ℤ) ≤ 33949:=by
      unfold P1.ModelAt.overhead
      rw [hs]
      omega
    have charge:B.card + rankCost ≤ fee M.overhead.toNat:=by
      have hh:M.overhead.toNat ≤ 33949:=by omega
      exact (Nat.add_le_add_right size rankCost).trans
        ((fee_exact hh (fee M.overhead.toNat)).mp le_rfl F.s F.U.natDegree (by omega) (by omega))
    have paid:=cover u D M (N \ B) fam (by omega) (by omega)
    rw [Nat.add_assoc] at total
    exact (total.trans (Nat.add_le_add_left charge _)).trans (paid.trans (le_max_right ..))
  · exact cheap ((le_of_not_gt many).trans (by decide +kernel))

/-- Use the whole-set rank exit before weakening to an allocated mark cap. -/
theorem mark_of_paid {cap:ℕ} (list:CJ0.ScalarList 179633 listFee)
    (cover:Paid 1 33949 cap):Protocol.MarkBound (max cheapCap cap):=by
  intro u Γ bad
  rcases Part15.rank_step u Γ bad with small | ⟨D,F,sub,loss,away⟩
  · exact small.trans ((by decide +kernel:Part15.tariff ≤ cheapCap).trans (le_max_left ..))
  refine pay_direction list cover (transport F) (Γ:=Γ) (N:=Part15.normalSlopes u Γ) loss ?_
  intro γ hγ
  obtain ⟨m⟩:=bad γ (sub hγ)
  exact ⟨m,away γ hγ m⟩

/-- Arbitrary subdivisions are possible through Paid.join. -/
theorem claim_of_paid {cap:ℕ} (list:CJ0.ScalarList 179633 listFee)
    (cover:Paid 1 33949 cap) (fits:cap ≤ markRoom):ProtocolClaim 6980 305 969:=by
  refine Protocol.claim_of_list_and_marks ?_ list (mark_of_paid list cover)
  have room:max cheapCap cap ≤ markRoom:=max_le (by decide +kernel) fits
  exact (Nat.add_le_add_right room listFee).trans (by decide +kernel)

end Koala6980.Rise07
