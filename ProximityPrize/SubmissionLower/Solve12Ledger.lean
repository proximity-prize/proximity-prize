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
import ProximityPrize.SubmissionLower.Hybrid86_13
import ProximityPrize.SubmissionLower.Hybrid86_14
import ProximityPrize.SubmissionLower.Hybrid86_15
import ProximityPrize.SubmissionLower.Hybrid86_16
import ProximityPrize.SubmissionLower.Hybrid86_17
import ProximityPrize.SubmissionLower.Hybrid86_18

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
  | initial (h:255890000000000000 ≤ cap)
  | panel (hj:3 ≤ j)
      (fee:Allow86 (box85 ⟨b,j,1⟩ 0) 434 cap)
  | packing (hb:5 ≤ b) (hj:5 ≤ j) (hv:42 ≤ b+5*j)
      (n:ℕ) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass)
      (r v:Shape) (pack:Packing r v) (ok:Available85 v)
      (bound:InBox (root85 ⟨b,j,1⟩ n) r) (hp:r.b < K1.p) (ht:r.t < K1.p)
      (fee:dot (raiseIndex v 288) (clip (box85 ⟨b,j,1⟩ n)) < 1920*288*(ord85 n)*(cap+1))
  | strong (hb:5 ≤ b) (hj:5 ≤ j) (hv:42 ≤ b+5*j)
      (n:ℕ) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass)
      (r v:Shape) (pack:Packing r v) (ok:Available86 v)
      (bound:InBox (root85 ⟨b,j,1⟩ n) r) (hp:r.b < K1.p) (ht:r.t < K1.p)
      (fee:dot (raiseIndex v 293) (clip (box85 ⟨b,j,1⟩ n)) < 1920*293*(ord85 n)*(cap+1))
  | crossed (hj:3 ≤ j) (n l:ℕ) (tab:PrefixCase b j n l) (h:l ≤ cap)
  | exhausted (hj:3 ≤ j) (n:ℕ) (short:Part27.prefixBound b j n < Part27.mass)
      (stop:Proof07.Stop b j n)

def Settled (b j:ℕ):Prop:=
  price b j ≤ Part27.combinedBudget ∧ Route b j (LeftOver b j)

private theorem wideP (b j:ℕ)
    (h:price b j ≤ Part27.combinedBudget ∧ 3 ≤ j ∧
       Allow86 (box85 ⟨b,j,1⟩ 0) 434 (LeftOver b j)) :
    Settled b j:=⟨h.1,Route.panel h.2.1 h.2.2⟩
private theorem wideA (b j n:ℕ) {r v:Shape}
    (pack:Packing r v) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass)
    (h:price b j ≤ Part27.combinedBudget ∧ 5 ≤ b ∧ 5 ≤ j ∧ 42 ≤ b+5*j ∧
       Available85 v ∧ InBox (root85 ⟨b,j,1⟩ n) r ∧ r.b < K1.p ∧ r.t < K1.p ∧
       dot (raiseIndex v 288) (clip (box85 ⟨b,j,1⟩ n)) < 1920*288*(ord85 n)*(LeftOver b j+1)) :
    Settled b j:=by
  obtain ⟨h,hb,hj,hv,ok,bound,hp,ht,fee⟩:=h
  exact ⟨h,Route.packing hb hj hv n short r v pack ok bound hp ht fee⟩

private theorem wideF (b j n:ℕ) {r v:Shape}
    (pack:Packing r v) (short:n=0 ∨ Part27.prefixBound b j n < Part27.mass)
    (h:price b j ≤ Part27.combinedBudget ∧ 5 ≤ b ∧ 5 ≤ j ∧ 42 ≤ b+5*j ∧
       Available86 v ∧ InBox (root85 ⟨b,j,1⟩ n) r ∧ r.b < K1.p ∧ r.t < K1.p ∧
       dot (raiseIndex v 293) (clip (box85 ⟨b,j,1⟩ n)) < 1920*293*(ord85 n)*(LeftOver b j+1)) :
    Settled b j:=by
  obtain ⟨h,hb,hj,hv,ok,bound,hp,ht,fee⟩:=h
  exact ⟨h,Route.strong hb hj hv n short r v pack ok bound hp ht fee⟩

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
  · exact wideA 23 5 0 packZ7 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 24 5 437 packZ1 (Or.inr (projected_short 437 437 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 5 444 packZ1 (Or.inr (projected_short 444 444 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 5 452 packZ1 (Or.inr (projected_short 452 452 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 5 461 packZ1 (Or.inr (projected_short 461 461 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 5 471 packZ1 (Or.inr (projected_short 471 471 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 5 481 packZ0 (Or.inr (projected_short 481 481 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 5 493 packZ0 (Or.inr (projected_short 493 493 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 5 506 packZ0 (Or.inr (projected_short 506 506 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 5 522 packZ0 (Or.inr (projected_short 522 522 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 33 5 540 packZ0 (Or.inr (projected_short 540 540 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 34 5 563 packZ0 (Or.inr (projected_short 563 563 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 35 5 593 packZ0 (Or.inr (projected_short 593 593 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 36 5 633 packZ0 (Or.inr (projected_short 588 588 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 37 5 674 packZ0 (Or.inr (projected_short 570 570 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)

private theorem bill6 {b:ℕ} (h₁:6 ≤ 3*b) (h₂:b ≤ lastB 6):Settled b 6:=by
  have lo : 2 ≤ b:=by omega
  have hi : b ≤ 34:=h₂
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
  · exact wideA 14 6 0 packZ9 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 15 6 0 packZ8 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 16 6 0 packZ1 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 17 6 0 packZ1 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 18 6 428 packZ1 (Or.inr (projected_short 428 428 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 19 6 434 packZ1 (Or.inr (projected_short 434 434 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 20 6 441 packZ1 (Or.inr (projected_short 441 441 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 21 6 448 packZ1 (Or.inr (projected_short 448 448 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 22 6 455 packZ1 (Or.inr (projected_short 455 455 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 6 463 packZ0 (Or.inr (projected_short 463 463 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 6 472 packZ0 (Or.inr (projected_short 472 472 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 6 482 packZ0 (Or.inr (projected_short 482 482 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 6 493 packZ0 (Or.inr (projected_short 493 493 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 6 504 packZ0 (Or.inr (projected_short 504 504 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 6 518 packZ0 (Or.inr (projected_short 518 518 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 6 533 packZ0 (Or.inr (projected_short 533 533 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 6 551 packZ0 (Or.inr (projected_short 551 551 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 6 572 packZ0 (Or.inr (projected_short 572 572 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 6 599 packZ0 (Or.inr (projected_short 599 599 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 33 6 636 packZ0 (Or.inr (projected_short 636 636 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 34 6 691 packZ0 (Or.inr (projected_short 651 651 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)

private theorem bill7 {b:ℕ} (h₁:7 ≤ 3*b) (h₂:b ≤ lastB 7):Settled b 7:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 32:=h₂
  interval_cases b
  · exact wideP 3 7 (by unfold Allow86; decide)
  · exact wideP 4 7 (by unfold Allow86; decide)
  · exact wideP 5 7 (by unfold Allow86; decide)
  · exact wideP 6 7 (by unfold Allow86; decide)
  · exact wideP 7 7 (by unfold Allow86; decide)
  · exact wideP 8 7 (by unfold Allow86; decide)
  · exact wideA 9 7 0 packZ12 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 10 7 0 packZ13 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 11 7 0 packZ14 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 12 7 0 packZ15 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 13 7 0 packZ16 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideA 14 7 434 packZ5 (Or.inr (projected_short 434 434 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 7 440 packZ5 (Or.inr (projected_short 440 440 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 16 7 447 packZ0 (Or.inr (projected_short 447 447 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 17 7 454 packZ0 (Or.inr (projected_short 454 454 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 18 7 461 packZ0 (Or.inr (projected_short 461 461 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 19 7 469 packZ0 (Or.inr (projected_short 469 469 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 20 7 478 packZ0 (Or.inr (projected_short 478 478 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 21 7 487 packZ0 (Or.inr (projected_short 487 487 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 22 7 497 packZ0 (Or.inr (projected_short 497 497 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 23 7 508 packZ0 (Or.inr (projected_short 508 508 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 24 7 521 packZ0 (Or.inr (projected_short 521 521 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 25 7 535 packZ0 (Or.inr (projected_short 535 535 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 26 7 551 packZ0 (Or.inr (projected_short 551 551 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 27 7 569 packZ0 (Or.inr (projected_short 569 569 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 7 591 packZ0 (Or.inr (projected_short 591 591 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 7 618 packZ0 (Or.inr (projected_short 618 618 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 30 7 654 packZ0 (Or.inr (projected_short 654 654 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 31 7 708 packZ0 (Or.inr (projected_short 708 708 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 32 7 808 packZ0 (Or.inr (projected_short 729 729 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)

private theorem bill8 {b:ℕ} (h₁:8 ≤ 3*b) (h₂:b ≤ lastB 8):Settled b 8:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 29:=h₂
  interval_cases b
  · exact wideP 3 8 (by unfold Allow86; decide)
  · exact wideP 4 8 (by unfold Allow86; decide)
  · exact wideP 5 8 (by unfold Allow86; decide)
  · exact wideA 6 8 0 packZ11 (Or.inl rfl)
      (by unfold Available85 InBox; decide)
  · exact wideF 7 8 0 packZ18 (Or.inl rfl)
      (by unfold Available86 InBox; decide)
  · exact wideA 8 8 432 packZ10 (Or.inr (projected_short 432 432 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 8 437 packZ0 (Or.inr (projected_short 437 437 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 8 443 packZ0 (Or.inr (projected_short 443 443 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 8 450 packZ0 (Or.inr (projected_short 450 450 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 8 456 packZ0 (Or.inr (projected_short 456 456 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 8 463 packZ3 (Or.inr (projected_short 463 463 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 14 8 471 packZ3 (Or.inr (projected_short 471 471 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 15 8 479 packZ3 (Or.inr (projected_short 479 479 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 16 8 488 packZ6 (Or.inr (projected_short 488 488 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 17 8 498 packZ6 (Or.inr (by rw [Proof07.Prefix.prefix_eq]; decide +kernel))
      (by unfold Available85 InBox; decide)
  · exact wideA 18 8 508 packZ17 (Or.inr (by rw [Proof07.Prefix.prefix_eq]; decide +kernel))
      (by unfold Available85 InBox; decide)
  · exact crossed PrefixCase.row01 (by decide)
  · exact crossed PrefixCase.row02 (by decide)
  · exact crossed PrefixCase.row03 (by decide)
  · exact crossed PrefixCase.row04 (by decide)
  · exact crossed PrefixCase.row05 (by decide)
  · exact crossed PrefixCase.row06 (by decide)
  · exact crossed PrefixCase.row07 (by decide)
  · exact crossed PrefixCase.row08 (by decide)
  · exact wideA 27 8 697 packZ4 (Or.inr (projected_short 697 697 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 28 8 762 packZ0 (Or.inr (projected_short 762 762 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 29 8 932 packZ0 (Or.inr (projected_short 868 868 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)

private theorem bill9 {b:ℕ} (h₁:9 ≤ 3*b) (h₂:b ≤ lastB 9):Settled b 9:=by
  have lo : 3 ≤ b:=by omega
  have hi : b ≤ 25:=h₂
  interval_cases b
  · exact wideP 3 9 (by unfold Allow86; decide)
  · exact wideP 4 9 (by unfold Allow86; decide)
  · exact wideA 5 9 445 packZ3 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 6 9 451 packZ3 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 9 458 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 9 464 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 9 477 packZ0 (Or.inr (projected_short 477 477 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 9 485 packZ0 (Or.inr (projected_short 485 485 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 9 494 packZ2 (Or.inr (projected_short 494 494 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 9 503 packZ2 (Or.inr (projected_short 503 503 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 9 513 packZ2 (Or.inr (projected_short 513 513 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact crossed PrefixCase.row09 (by decide)
  · exact crossed PrefixCase.row10 (by decide)
  · exact crossed PrefixCase.row11 (by decide)
  · exact crossed PrefixCase.row12 (by decide)
  · exact crossed PrefixCase.row13 (by decide)
  · exact crossed PrefixCase.row14 (by decide)
  · exact crossed PrefixCase.row15 (by decide)
  · exact crossed PrefixCase.row16 (by decide)
  · exact crossed PrefixCase.row17 (by decide)
  · exact crossed PrefixCase.row18 (by decide)
  · exact crossed PrefixCase.row19 (by decide)
  · exact crossed PrefixCase.row20 (by decide)

private theorem bill10 {b:ℕ} (h₁:10 ≤ 3*b) (h₂:b ≤ lastB 10):Settled b 10:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 20:=h₂
  interval_cases b
  · exact wideP 4 10 (by unfold Allow86; decide)
  · exact wideA 5 10 489 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 6 10 497 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 10 506 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 10 516 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 10 526 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 10 549 packZ2 (Or.inr (projected_short 549 549 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 10 563 packZ2 (Or.inr (projected_short 563 563 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 10 578 packZ4 (Or.inr (projected_short 578 578 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact crossed PrefixCase.row21 (by decide)
  · exact crossed PrefixCase.row22 (by decide)
  · exact crossed PrefixCase.row23 (by decide)
  · exact crossed PrefixCase.row24 (by decide)
  · exact crossed PrefixCase.row25 (by decide)
  · exact crossed PrefixCase.row26 (by decide)
  · exact crossed PrefixCase.row27 (by decide)
  · exact exhausted 20 10 ⟨by decide,by decide,1158,Proof08.end20_10,by unfold Proof07.Stop; decide⟩

private theorem bill11 {b:ℕ} (h₁:11 ≤ 3*b) (h₂:b ≤ lastB 11):Settled b 11:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 14:=h₂
  interval_cases b
  · exact wideP 4 11 (by unfold Allow86; decide)
  · exact wideA 5 11 558 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 6 11 572 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 7 11 587 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 8 11 604 packZ0 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 9 11 624 packZ2 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 10 11 647 packZ2 (Or.inr (short_rect (by decide) (by intros; omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 11 11 729 packZ2 (Or.inr (projected_short 729 729 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 12 11 793 packZ4 (Or.inr (projected_short 793 793 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact wideA 13 11 950 packZ2 (Or.inr (projected_short 950 950 (by decide) (by intros; omega) (by intros; omega) (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)))
      (by unfold Available85 InBox; decide)
  · exact exhausted 14 11 ⟨by decide,by decide,1069,Proof08.end14_11,by unfold Proof07.Stop; decide⟩

private theorem bill12 {b:ℕ} (h₁:12 ≤ 3*b) (h₂:b ≤ lastB 12):Settled b 12:=by
  have lo : 4 ≤ b:=by omega
  have hi : b ≤ 7:=h₂
  interval_cases b
  · exact wideP 4 12 (by unfold Allow86; decide)
  · exact exhausted 5 12 ⟨by decide,by decide,993,Proof08.end5_12,by unfold Proof07.Stop; decide⟩
  · exact exhausted 6 12 ⟨by decide,by decide,993,Proof08.end6_12,by unfold Proof07.Stop; decide⟩
  · exact exhausted 7 12 ⟨by decide,by decide,993,Proof08.end7_12,by unfold Proof07.Stop; decide⟩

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
