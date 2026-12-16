import ProximityPrize.SubmissionLower.HeadLedger85
import ProximityPrize.SubmissionLower.Solve12Rates
import ProximityPrize.SubmissionLower.Flexible85
import ProximityPrize.SubmissionLower.Large86
import ProximityPrize.SubmissionLower.Witness86
import ProximityPrize.SubmissionLower.Hybrid86_0
import ProximityPrize.SubmissionLower.Hybrid86_1
import ProximityPrize.SubmissionLower.Hybrid86_2
import ProximityPrize.SubmissionLower.Hybrid86_3
import ProximityPrize.SubmissionLower.Hybrid86_4
import ProximityPrize.SubmissionLower.Hybrid86_5
import ProximityPrize.SubmissionLower.Hybrid86_6
import ProximityPrize.SubmissionLower.Hybrid86_7
import ProximityPrize.SubmissionLower.Hybrid86_8
import ProximityPrize.SubmissionLower.Hybrid86_9
import ProximityPrize.SubmissionLower.Hybrid86_10
import ProximityPrize.SubmissionLower.Hybrid86_11
import ProximityPrize.SubmissionLower.Hybrid86_12

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Koala6979.Solve12
noncomputable section
open Join03
open K1_13 (Shape InBox)
open Part41 (residual clip bank)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Proof07 (dot Packing)
open Proof07.Retained (Allow86)
open Proof08 (PrefixCase short_rect projected_short Active)
open Packs

def LeftOver (b j:ℕ):=Part27.combinedBudget-price b j

inductive Route (b j cap:ℕ):Prop where
  | initial (h:254800000000000000 ≤ cap)
  | panel (hj:3 ≤ j)
      (fee:Allow86 (box85 ⟨b,j,1⟩ 0) 428 cap)
  | packing (hb:5 ≤ b) (hj:5 ≤ j) (hv:44 ≤ b+5*j)
      (n:ℕ) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass)
      (r v:Shape) (pack:Packing r v) (ok:Available85 v)
      (bound:InBox (root85 ⟨b,j,1⟩ n) r) (hp:r.b < K1.p) (ht:r.t < K1.p)
      (fee:dot (raiseIndex v 321) (clip (box85 ⟨b,j,1⟩ n)) < 1920*321*(ord85 n)*(cap+1))
  | crossed (hj:3 ≤ j) (n l:ℕ) (tab:PrefixCase b j n l) (h:l ≤ cap)
  | exhausted (hj:3 ≤ j) (n:ℕ) (short:Part27.prefixBound b j n < Part27.mass)
      (stop:Proof07.Stop b j n)

def Settled (b j:ℕ):Prop:=
  price b j ≤ Part27.combinedBudget ∧ Route b j (LeftOver b j)

private theorem wideP (b j:ℕ)
    (h:price b j ≤ Part27.combinedBudget ∧ 3 ≤ j ∧
       Allow86 (box85 ⟨b,j,1⟩ 0) 428 (LeftOver b j)) :
    Settled b j:=⟨h.1,Route.panel h.2.1 h.2.2⟩
private theorem wideA (b j n:ℕ) {r v:Shape}
    (pack:Packing r v) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass)
    (h:price b j ≤ Part27.combinedBudget ∧ 5 ≤ b ∧ 5 ≤ j ∧ 44 ≤ b+5*j ∧
       Available85 v ∧ InBox (root85 ⟨b,j,1⟩ n) r ∧ r.b < K1.p ∧ r.t < K1.p ∧
       dot (raiseIndex v 321) (clip (box85 ⟨b,j,1⟩ n)) < 1920*321*(ord85 n)*(LeftOver b j+1)) :
    Settled b j:=by
  obtain ⟨h,hb,hj,hv,ok,bound,hp,ht,fee⟩:=h
  exact ⟨h,Route.packing hb hj hv n short r v pack ok bound hp ht fee⟩

private theorem crossed {b j n l:ℕ} (p:PrefixCase b j n l)
    (h:price b j ≤ Part27.combinedBudget ∧ 3 ≤ j ∧ l ≤ LeftOver b j) :
    Settled b j:=⟨h.1,Route.crossed h.2.1 n l p h.2.2⟩

private theorem exhausted (b j:ℕ) (h:price b j ≤ Part27.combinedBudget ∧ 3 ≤ j ∧
    ∃ n,Part27.prefixBound b j n < Part27.mass ∧ Proof07.Stop b j n) :
    Settled b j:=by
  obtain ⟨h,hj,n,s,e⟩:=h
  exact ⟨h,Route.exhausted hj n s e⟩

private theorem bill3 {b:ℕ} (h₁:3 ≤ 3*b) (h₂:b ≤ lastB 3):Settled b 3:=by
  have lo : 1 ≤ b:=by omega
  have hi : b ≤ 41:=h₂
  interval_cases b
  · exact wideP 1 3 (by unfold Allow86; decide)
  · exact wideP 2 3 (by unfold Allow86; decide)
  · exact wideP 3 3 (by unfold Allow86; decide)
  · exact wideP 4 3 (by unfold Allow86; decide)
  · exact wideP 5 3 (by unfold Allow86; decide)
  · exact wideP 6 3 (by unfold Allow86; decide)
  · exact wideP 7 3 (by unfold Allow86; decide)
  · exact wideP 8 3 (by unfold Allow86; decide)
  · exact wideP 9 3 (by unfold Allow86; decide)
  · exact wideP 10 3 (by unfold Allow86; decide)
  · exact wideP 11 3 (by unfold Allow86; decide)
  · exact wideP 12 3 (by unfold Allow86; decide)
  · exact wideP 13 3 (by unfold Allow86; decide)
  · exact wideP 14 3 (by unfold Allow86; decide)
  · exact wideP 15 3 (by unfold Allow86; decide)
  · exact wideP 16 3 (by unfold Allow86; decide)
  · exact wideP 17 3 (by unfold Allow86; decide)
  · exact wideP 18 3 (by unfold Allow86; decide)
  · exact wideP 19 3 (by unfold Allow86; decide)
  · exact wideP 20 3 (by unfold Allow86; decide)
  · exact wideP 21 3 (by unfold Allow86; decide)
  · exact wideP 22 3 (by unfold Allow86; decide)
  · exact wideP 23 3 (by unfold Allow86; decide)
  · exact wideP 24 3 (by unfold Allow86; decide)
  · exact wideP 25 3 (by unfold Allow86; decide)
  · exact wideP 26 3 (by unfold Allow86; decide)
  · exact wideP 27 3 (by unfold Allow86; decide)
  · exact wideP 28 3 (by unfold Allow86; decide)
  · exact wideP 29 3 (by unfold Allow86; decide)
  · exact wideP 30 3 (by unfold Allow86; decide)
  · exact wideP 31 3 (by unfold Allow86; decide)
  · exact wideP 32 3 (by unfold Allow86; decide)
  · exact wideP 33 3 (by unfold Allow86; decide)
  · exact wideP 34 3 (by unfold Allow86; decide)
  · exact wideP 35 3 (by unfold Allow86; decide)
  · exact wideP 36 3 (by unfold Allow86; decide)
  · exact wideP 37 3 (by unfold Allow86; decide)
  · exact wideP 38 3 (by unfold Allow86; decide)
  · exact wideP 39 3 (by unfold Allow86; decide)
  · exact wideP 40 3 (by unfold Allow86; decide)
  · exact wideP 41 3 (by unfold Allow86; decide)

private theorem bill4 {b:ℕ} (h₁:4 ≤ 3*b) (h₂:b ≤ lastB 4):Settled b 4:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 39:=h₂
  interval_cases b
  · exact wideP 2 4 (by unfold Allow86; decide)
  · exact wideP 3 4 (by unfold Allow86; decide)
  · exact wideP 4 4 (by unfold Allow86; decide)
  · exact wideP 5 4 (by unfold Allow86; decide)
  · exact wideP 6 4 (by unfold Allow86; decide)
  · exact wideP 7 4 (by unfold Allow86; decide)
  · exact wideP 8 4 (by unfold Allow86; decide)
  · exact wideP 9 4 (by unfold Allow86; decide)
  · exact wideP 10 4 (by unfold Allow86; decide)
  · exact wideP 11 4 (by unfold Allow86; decide)
  · exact wideP 12 4 (by unfold Allow86; decide)
  · exact wideP 13 4 (by unfold Allow86; decide)
  · exact wideP 14 4 (by unfold Allow86; decide)
  · exact wideP 15 4 (by unfold Allow86; decide)
  · exact wideP 16 4 (by unfold Allow86; decide)
  · exact wideP 17 4 (by unfold Allow86; decide)
  · exact wideP 18 4 (by unfold Allow86; decide)
  · exact wideP 19 4 (by unfold Allow86; decide)
  · exact wideP 20 4 (by unfold Allow86; decide)
  · exact wideP 21 4 (by unfold Allow86; decide)
  · exact wideP 22 4 (by unfold Allow86; decide)
  · exact wideP 23 4 (by unfold Allow86; decide)
  · exact wideP 24 4 (by unfold Allow86; decide)
  · exact wideP 25 4 (by unfold Allow86; decide)
  · exact wideP 26 4 (by unfold Allow86; decide)
  · exact wideP 27 4 (by unfold Allow86; decide)
  · exact wideP 28 4 (by unfold Allow86; decide)
  · exact wideP 29 4 (by unfold Allow86; decide)
  · exact wideP 30 4 (by unfold Allow86; decide)
  · exact wideP 31 4 (by unfold Allow86; decide)
  · exact wideP 32 4 (by unfold Allow86; decide)
  · exact wideP 33 4 (by unfold Allow86; decide)
  · exact wideP 34 4 (by unfold Allow86; decide)
  · exact wideP 35 4 (by unfold Allow86; decide)
  · exact wideP 36 4 (by unfold Allow86; decide)
  · exact wideP 37 4 (by unfold Allow86; decide)
  · exact wideP 38 4 (by unfold Allow86; decide)
  · exact wideP 39 4 (by unfold Allow86; decide)

private theorem bill5 {b:ℕ} (h₁:5 ≤ 3*b) (h₂:b ≤ lastB 5):Settled b 5:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 37:=h₂
  interval_cases b
  · exact wideP 2 5 (by unfold Allow86; decide)
  · exact wideP 3 5 (by unfold Allow86; decide)
  · exact wideP 4 5 (by unfold Allow86; decide)
  · exact wideP 5 5 (by unfold Allow86; decide)
  · exact wideP 6 5 (by unfold Allow86; decide)
  · exact wideP 7 5 (by unfold Allow86; decide)
  · exact wideP 8 5 (by unfold Allow86; decide)
  · exact wideP 9 5 (by unfold Allow86; decide)
  · exact wideP 10 5 (by unfold Allow86; decide)
  · exact wideP 11 5 (by unfold Allow86; decide)
  · exact wideP 12 5 (by unfold Allow86; decide)
  · exact wideP 13 5 (by unfold Allow86; decide)
  · exact wideP 14 5 (by unfold Allow86; decide)
  · exact wideP 15 5 (by unfold Allow86; decide)
  · exact wideP 16 5 (by unfold Allow86; decide)
  · exact wideP 17 5 (by unfold Allow86; decide)
  · exact wideP 18 5 (by unfold Allow86; decide)
  · exact wideP 19 5 (by unfold Allow86; decide)
  · exact wideP 20 5 (by unfold Allow86; decide)
  · exact wideP 21 5 (by unfold Allow86; decide)
  · exact wideP 22 5 (by unfold Allow86; decide)
  · exact wideP 23 5 (by unfold Allow86; decide)
  · exact wideP 24 5 (by unfold Allow86; decide)
  · exact wideP 25 5 (by unfold Allow86; decide)
  · exact wideP 26 5 (by unfold Allow86; decide)
  · exact wideP 27 5 (by unfold Allow86; decide)
  · exact wideA 28 5 458 packZ0 (Or.inr (projected_short 458 458 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 5 468 packZ0 (Or.inr (projected_short 468 468 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 5 479 packZ0 (Or.inr (projected_short 479 479 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 5 491 packZ0 (Or.inr (projected_short 491 491 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 5 505 packZ0 (Or.inr (projected_short 505 505 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 33 5 521 packZ0 (Or.inr (projected_short 521 521 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 34 5 540 packZ0 (Or.inr (projected_short 540 540 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 35 5 564 packZ0 (Or.inr (projected_short 564 564 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 36 5 598 packZ0 (Or.inr (projected_short 588 588 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 37 5 636 packZ0 (Or.inr (projected_short 570 570 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)

private theorem bill6 {b:ℕ} (h₁:6 ≤ 3*b) (h₂:b ≤ lastB 6):Settled b 6:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 35:=h₂
  interval_cases b
  · exact wideP 2 6 (by unfold Allow86; decide)
  · exact wideP 3 6 (by unfold Allow86; decide)
  · exact wideP 4 6 (by unfold Allow86; decide)
  · exact wideP 5 6 (by unfold Allow86; decide)
  · exact wideP 6 6 (by unfold Allow86; decide)
  · exact wideP 7 6 (by unfold Allow86; decide)
  · exact wideP 8 6 (by unfold Allow86; decide)
  · exact wideP 9 6 (by unfold Allow86; decide)
  · exact wideP 10 6 (by unfold Allow86; decide)
  · exact wideP 11 6 (by unfold Allow86; decide)
  · exact wideP 12 6 (by unfold Allow86; decide)
  · exact wideP 13 6 (by unfold Allow86; decide)
  · exact wideP 14 6 (by unfold Allow86; decide)
  · exact wideA 15 6 0 packZ2 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 16 6 0 packZ2 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 17 6 0 packZ2 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 18 6 0 packZ2 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 19 6 0 packZ2 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 20 6 0 packZ2 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 21 6 0 packZ2 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 22 6 444 packZ0 (Or.inr (projected_short 444 444 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 6 452 packZ0 (Or.inr (projected_short 452 452 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 6 460 packZ0 (Or.inr (projected_short 460 460 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 6 469 packZ0 (Or.inr (projected_short 469 469 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 6 479 packZ0 (Or.inr (projected_short 479 479 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 6 489 packZ0 (Or.inr (projected_short 489 489 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 6 501 packZ0 (Or.inr (projected_short 501 501 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 6 515 packZ0 (Or.inr (projected_short 515 515 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 6 531 packZ0 (Or.inr (projected_short 531 531 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 6 549 packZ0 (Or.inr (projected_short 549 549 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 6 572 packZ0 (Or.inr (projected_short 572 572 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 33 6 600 packZ0 (Or.inr (projected_short 600 600 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 34 6 642 packZ0 (Or.inr (projected_short 642 642 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 35 6 699 packZ0 (Or.inr (projected_short 628 628 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)

private theorem bill7 {b:ℕ} (h₁:7 ≤ 3*b) (h₂:b ≤ lastB 7):Settled b 7:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 33:=h₂
  interval_cases b
  · exact wideP 3 7 (by unfold Allow86; decide)
  · exact wideP 4 7 (by unfold Allow86; decide)
  · exact wideP 5 7 (by unfold Allow86; decide)
  · exact wideP 6 7 (by unfold Allow86; decide)
  · exact wideP 7 7 (by unfold Allow86; decide)
  · exact wideP 8 7 (by unfold Allow86; decide)
  · exact wideA 9 7 0 packZ7 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 10 7 0 packZ7 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 11 7 0 packZ6 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 12 7 0 packZ6 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 13 7 0 packZ12 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 14 7 0 packZ11 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 15 7 431 packZ0 (Or.inr (by rw [Proof07.Prefix.prefix_eq]; decide +kernel))
      (by unfold Available85 InBox; decide)
  · exact wideA 16 7 436 packZ0 (Or.inr (projected_short 436 436 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 17 7 443 packZ0 (Or.inr (projected_short 443 443 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 18 7 450 packZ0 (Or.inr (projected_short 450 450 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 19 7 457 packZ0 (Or.inr (projected_short 457 457 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 20 7 465 packZ0 (Or.inr (projected_short 465 465 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 21 7 474 packZ0 (Or.inr (projected_short 474 474 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 22 7 483 packZ0 (Or.inr (projected_short 483 483 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 7 493 packZ0 (Or.inr (projected_short 493 493 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 7 505 packZ0 (Or.inr (projected_short 505 505 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 7 517 packZ0 (Or.inr (projected_short 517 517 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 7 531 packZ0 (Or.inr (projected_short 531 531 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 7 548 packZ0 (Or.inr (projected_short 548 548 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 7 566 packZ0 (Or.inr (projected_short 566 566 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 7 589 packZ0 (Or.inr (projected_short 589 589 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 7 618 packZ0 (Or.inr (projected_short 618 618 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 7 656 packZ0 (Or.inr (projected_short 656 656 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 7 719 packZ0 (Or.inr (projected_short 719 719 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact exhausted 33 7 ⟨by decide,by decide,945,Proof08.end33_7,by unfold Proof07.Stop; decide⟩

private theorem bill8 {b:ℕ} (h₁:8 ≤ 3*b) (h₂:b ≤ lastB 8):Settled b 8:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 30:=h₂
  interval_cases b
  · exact wideP 3 8 (by unfold Allow86; decide)
  · exact wideP 4 8 (by unfold Allow86; decide)
  · exact wideP 5 8 (by unfold Allow86; decide)
  · exact wideA 6 8 0 packZ4 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 7 8 0 packZ4 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 8 8 0 packZ4 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 9 8 0 packZ0 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 10 8 0 packZ0 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 11 8 439 packZ0 (Or.inr (projected_short 439 439 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 8 445 packZ0 (Or.inr (projected_short 445 445 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 8 452 packZ0 (Or.inr (projected_short 452 452 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 8 459 packZ0 (Or.inr (projected_short 459 459 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 8 466 packZ3 (Or.inr (projected_short 466 466 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 16 8 474 packZ3 (Or.inr (projected_short 474 474 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 17 8 483 packZ3 (Or.inr (projected_short 483 483 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 18 8 492 packZ3 (Or.inr (projected_short 492 492 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 19 8 503 packZ3 (Or.inr (projected_short 503 503 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 20 8 514 packZ1 (Or.inr (projected_short 514 514 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 21 8 526 packZ1 (Or.inr (projected_short 526 526 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 22 8 540 packZ1 (Or.inr (projected_short 540 540 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 8 556 packZ1 (Or.inr (projected_short 556 556 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 8 573 packZ1 (Or.inr (projected_short 573 573 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 8 595 packZ1 (Or.inr (projected_short 595 595 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 8 620 packZ1 (Or.inr (projected_short 620 620 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 8 653 packZ1 (Or.inr (projected_short 653 653 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 8 697 packZ0 (Or.inr (projected_short 697 697 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 8 770 packZ0 (Or.inr (projected_short 770 770 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact exhausted 30 8 ⟨by decide,by decide,1037,Proof08.end30_8,by unfold Proof07.Stop; decide⟩

private theorem bill9 {b:ℕ} (h₁:9 ≤ 3*b) (h₂:b ≤ lastB 9):Settled b 9:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 26:=h₂
  interval_cases b
  · exact wideP 3 9 (by unfold Allow86; decide)
  · exact wideP 4 9 (by unfold Allow86; decide)
  · exact wideA 5 9 435 packZ4 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 6 9 440 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 9 446 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 9 453 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 9 464 packZ0 (Or.inr (projected_short 464 464 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 9 472 packZ0 (Or.inr (projected_short 472 472 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 9 480 packZ0 (Or.inr (projected_short 480 480 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 9 488 packZ3 (Or.inr (projected_short 488 488 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 9 497 packZ1 (Or.inr (projected_short 497 497 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 9 507 packZ1 (Or.inr (projected_short 507 507 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 9 518 packZ10 (Or.inr (projected_short 518 518 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact crossed PrefixCase.row01 (by decide)
  · exact crossed PrefixCase.row02 (by decide)
  · exact crossed PrefixCase.row03 (by decide)
  · exact crossed PrefixCase.row04 (by decide)
  · exact crossed PrefixCase.row05 (by decide)
  · exact crossed PrefixCase.row06 (by decide)
  · exact crossed PrefixCase.row07 (by decide)
  · exact crossed PrefixCase.row08 (by decide)
  · exact crossed PrefixCase.row09 (by decide)
  · exact crossed PrefixCase.row10 (by decide)
  · exact exhausted 26 9 ⟨by decide,by decide,1190,Proof08.end26_9,by unfold Proof07.Stop; decide⟩

private theorem bill10 {b:ℕ} (h₁:10 ≤ 3*b) (h₂:b ≤ lastB 10):Settled b 10:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 21:=h₂
  interval_cases b
  · exact wideP 4 10 (by unfold Allow86; decide)
  · exact wideA 5 10 475 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 6 10 483 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 10 491 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 10 500 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 10 509 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 10 530 packZ0 (Or.inr (projected_short 530 530 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 10 542 packZ1 (Or.inr (projected_short 542 542 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 10 555 packZ1 (Or.inr (projected_short 555 555 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 10 570 packZ9 (Or.inr (projected_short 570 570 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact crossed PrefixCase.row11 (by decide)
  · exact crossed PrefixCase.row12 (by decide)
  · exact crossed PrefixCase.row13 (by decide)
  · exact crossed PrefixCase.row14 (by decide)
  · exact crossed PrefixCase.row15 (by decide)
  · exact crossed PrefixCase.row16 (by decide)
  · exact crossed PrefixCase.row17 (by decide)
  · exact exhausted 21 10 ⟨by decide,by decide,1158,Proof08.end21_10,by unfold Proof07.Stop; decide⟩

private theorem bill11 {b:ℕ} (h₁:11 ≤ 3*b) (h₂:b ≤ lastB 11):Settled b 11:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 15:=h₂
  interval_cases b
  · exact wideP 4 11 (by unfold Allow86; decide)
  · exact wideA 5 11 537 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 6 11 549 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 11 563 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 11 578 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 11 594 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 11 613 packZ1 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 11 671 packZ1 (Or.inr (projected_short 671 671 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 11 709 packZ5 (Or.inr (projected_short 709 709 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 11 764 packZ5 (Or.inr (projected_short 764 764 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 11 872 packZ8 (Or.inr (projected_short 872 872 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact exhausted 15 11 ⟨by decide,by decide,1069,Proof08.end15_11,by unfold Proof07.Stop; decide⟩

private theorem bill12 {b:ℕ} (h₁:12 ≤ 3*b) (h₂:b ≤ lastB 12):Settled b 12:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 8:=h₂
  interval_cases b
  · exact wideP 4 12 (by unfold Allow86; decide)
  · exact wideA 5 12 669 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 6 12 704 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact exhausted 7 12 ⟨by decide,by decide,993,Proof08.end7_12,by unfold Proof07.Stop; decide⟩
  · exact exhausted 8 12 ⟨by decide,by decide,993,Proof08.end8_12,by unfold Proof07.Stop; decide⟩

theorem ledger {b j:ℕ} (hs:State b j):Settled b j:=by
  rcases hs with ⟨rfl,rfl⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact ⟨by decide,Route.initial (by decide)⟩
  interval_cases j
  · exact bill3 h₃ h₄
  · exact bill4 h₃ h₄
  · exact bill5 h₃ h₄
  · exact bill6 h₃ h₄
  · exact bill7 h₃ h₄
  · exact bill8 h₃ h₄
  · exact bill9 h₃ h₄
  · exact bill10 h₃ h₄
  · exact bill11 h₃ h₄
  · exact bill12 h₃ h₄

theorem head_fee {w:Word} (H:Head w) :
    price (shape4 H.product).b (shape4 H.product).j ≤ Part27.combinedBudget:=
  (ledger (head_state H)).1

theorem head_route {w:Word} (H:Head w) :
    Route (shape4 H.product).b (shape4 H.product).j
      (Part27.combinedBudget - price (shape4 H.product).b (shape4 H.product).j):=
  (ledger (head_state H)).2

end
end Koala6979.Solve12
