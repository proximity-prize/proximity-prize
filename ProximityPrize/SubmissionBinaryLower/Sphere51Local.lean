import ProximityPrize.SubmissionBinaryLower.FourthJetPrice49
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6300
open Point39
open B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
namespace Point39

structure Reserve51 (K r w a v i u ρ:ℤ):Prop where
  pos : 0≤ρ
  floor : 8*K-4*w-34-31*i≤ρ
  bill : 5*(8*K-4*w-34-31*i)-40*r≤3*ρ
  large : 0<8*K-4*w-34-31*i → 5*(8*K-4*w-34-31*i)-40*r+66≤3*ρ
  pole : u=0 ∨ (u=1 ∧ v=0 ∧ 3≤a ∧ 1≤K+i ∧ 2≤r+i)

structure Valid51 (t : ℤ) (d : Spec) (P : Weight) (Q:ℤ) : Prop where
  zero : ∀ {K r w e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H 0 c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=0) → 0≤ z → (t= -512 → z=0) →
    H%16=0 → w≤ r+i → (e=1 → w< r) → (w<0 → -w≤ K) → (v=1 → e=0 ∧ 2≤ r ∧ w≤0 ∧ (w<0 → 1-w≤ K)) →
    Zero45 H (K-r+w) L xT yT →
    ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u ≤ P.localPrice K r w 0 e c L xT yT z v i b 0+Q*ρ
  far : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z → 16∣H → H≤ G → (G=H ∨ 2*H≤ G) → w≤ r →
    (2*G-i≤ r ∨ 2*G+a≤ w+r) →
    (4*(K-r+w)≤ H ∨ (4*(K-r+w)=2*H ∧ 0≤ L) ∨ 3*H≤4*(K-r+w)) →
    Far45 H (K-r+w) yT →
    ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u ≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
  near : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (3*H≤ G ∧ 2*G≤3*c)) →
    K=r-w → 3*w≤2*r+3*i-4*v → (16∣H ∧ (v=1 → 2≤ r ∧ e=1)) → 0≤ L → -H≤ xT →
    Near d G H a r w i L xT yT → ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u ≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ
  main : ∀ {K r w G e v i a H c L xT yT b z : ℤ}, Point6435 K r w e v i a H G c L xT →
    Range43 t H → 0≤ b → b ≤ i → 4*v-3*i+b≤2*K-w → (i=1 → e=1) → (v=1 → e=1) → 0≤ z →
    (G=H ∨ (G=2*H ∧ c=G) ∨ (G=3*H ∧ 2*G≤3*c) ∨ (4*H≤ G ∧ 4*H≤ c ∧ G-H≤ c)) →
    r< w → w=2*G+a-r → w≤2*r+i-4*v → 5*w≤4*G+4*r-2*e+5*i+2 →
    (2*H≤ G → d.rest*H≤ yT) →
    (G=2*H → 4*(K-r+w)≤9*H ∨ (4*(K-r+w)=10*H ∧ 0≤ L) ∨ 11*H≤4*(K-r+w)) →
    (G=3*H → (4*(K-r+w)≤15*H ∧ (4*(K-r+w)≤14*H ∨ 4*(K-r+w)=15*H)) ∨ (4*(K-r+w)=16*H ∧ 0≤ L ∧ -H≤ xT) ∨ 17*H≤4*(K-r+w)) →
    (G=H → Main d H (K-r+w) L xT yT) →
    (G=H → 7*H≤4*(K-r+w) → (4*(K-r+w)=7*H ∧ -8*H≤ yT) ∨ 8*H≤4*(K-r+w)) →
    ∀u ρ:ℤ,Reserve51 K r w a v i u ρ → (P.B-P.C-4*Q)*u ≤ P.localPrice K r w G e c L xT yT z v i b e+Q*ρ

end Point39
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
