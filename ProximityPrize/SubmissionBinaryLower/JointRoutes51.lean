import ProximityPrize.SubmissionBinaryLower.JointBoost51
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section

theorem mass_le51 (G U:K[X]) (sites:Finset L) :
    Mass G U sites≤(U.natDegree:ℤ):=by
  unfold Mass
  apply le_trans (b:=∑ x∈sites,((U.map jK).rootMultiplicity x:ℤ))
  · apply Finset.sum_le_sum
    intro x hx
    rw [extended_polynomial_order,extended_polynomial_order]
    split <;> omega
  · exact_mod_cast (sum_rootMultiplicity_le_natDegree (W:=U.map jK) sites).trans natDegree_map_le

variable {S:Source K} {p:K[X]}

private theorem q_top51 {P D:ℕ} {h l:K[X]} (f:Frame S P D h l p)
    (pos:0<P) : let q:=max S.e.natDegree p.natDegree
                S.U.natDegree=P*q ∨ (q=S.e.natDegree ∧ S.U.natDegree=P*q+P/2):=by
  intro q
  have t:=f.top
  by_cases a:p.natDegree≤S.e.natDegree
  · have z:q=S.e.natDegree:=max_eq_left a
    have:=Nat.mul_le_mul_left P a
    exact .inr ⟨z,by rw [z];omega⟩
  · have z:q=p.natDegree:=max_eq_right (by omega)
    have:=Nat.mul_le_mul_left P (show S.e.natDegree+1≤p.natDegree by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    exact .inl (by rw [z];omega)

theorem route32 (ne:Mixed51)
    (f:Frame S 128 16384 (hi51 5) (lo51 5) p)
    (b:S.U.natDegree≤18752):
    Witness S ((21504+2*S.U.natDegree)/5):=by
  by_cases y:S.U.natDegree≤7168
  · exact f.witness (f.direct _ (by omega))
  let q:=max S.e.natDegree p.natDegree
  have z:S.U.natDegree=128*q ∨ (q=S.e.natDegree ∧ S.U.natDegree=128*q+64):=
    q_top51 f (by decide)
  have a:S.e.natDegree≤q:=le_max_left _ _
  apply mixed_bound51 ne (j:=5) (by decide) f ((128+2*q)/5) q _ rfl
  all_goals norm_num [limit51] <;> omega

theorem level32E51 (ne:Mixed51) {D:KerD45Data} {s:KerD45Syzygy D} {p q:K[X]} {R T:E}
    (A:NativeAlphaData s p q R T)
    (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (J e:K[X]) (jn:J≠0) (en:e≠0)
    (gd:A.secondG B=J^(2^5)) (ed:B.den=e^(2^5))
    (num:2^5*J.natDegree=524288+B.den.natDegree)
    (sites:Finset L):
    let U:=alphaY (C A.eta) B.num B.den
    U.natDegree≤18752→5*Mass (A.secondG B) U sites≤21504+2*(U.natDegree:ℤ):=by
  intro U y
  obtain ⟨S,a,f,dy,dz,bound⟩:=prepare A B 5 J e jn en gd ed num sites low5 high5 16384
    (by decide) (linear_degree emb low5 6 (by decide) (by decide +kernel)) split5
  change S.U.natDegree=U.natDegree at dy
  change ∀ M:ℕ,Witness S M→Mass (A.secondG B) U sites≤(M:ℤ) at bound
  have:=bound _ (route32 ne f (by omega))
  omega

private theorem manyGrid51 {P D:ℕ} {h l:K[X]} (f:Frame S P D h l p)
    {q d y:ℕ} (de:S.e.natDegree=d) (qe:max d p.natDegree=q) (ye:S.U.natDegree=y)
    (n r T:ℕ) (te:y=P*d+T) (lo:128≤T)
    (sep:∀ i:Fin (n+1), i.val*T+128≤D ∨ D+128≤ i.val*T)
    (rp:0<r) (rl:r≤P) (ct:(d+q+128)*r<2*(n+1)*128):
    Witness S ((D+d+n*y+127)/r):=by
  obtain ⟨u,v⟩:=f.axes de (ye.trans te) (c:=d+q) (by rw [qe])
  apply f.witness
  apply grid u v (flat S) 1 n 0 127 r _ rp (by rwa [f.len])
  · rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
    dsimp only at eq
    have sj (a b:Fin (n+1)) (ab:a.val<b.val):a.val*T+128≤b.val*T:=by
      have:=Nat.mul_le_mul_right T (show a.val+1≤b.val by omega)
      rw [Nat.add_mul,one_mul] at this;omega
    have dif (a b:Fin (n+1)):a.val*T+128≤D+b.val*T ∨ D+b.val*T+128≤a.val*T:=by
      by_cases h:a.val≤b.val
      · have:=Nat.mul_le_mul_right T h
        have z:=sep 0
        simp at z
        omega
      have z:=sep ⟨a.val-b.val,by omega⟩
      dsimp only at z
      have ad:=Nat.sub_add_cancel (show b.val≤a.val by omega)
      have ad':(a.val-b.val)*T+b.val*T=a.val*T:=by rw [←Nat.add_mul,ad]
      omega
    have e:=dif j j'
    have e':=dif j' j
    have sepj:j.val*T=j'.val*T ∨ j.val*T+128≤j'.val*T ∨ j'.val*T+128≤j.val*T:=by
      rcases lt_trichotomy j.val j'.val with u|u|u
      · exact .inr (.inl (sj _ _ u))
      · exact .inl (by rw [u])
      · exact .inr (.inr (sj _ _ u))
    have a:j.val*T=j'.val*T:=by
      fin_cases i <;> fin_cases i' <;> simp at eq <;> omega
    have je:j=j':=by
      apply Fin.ext
      rcases lt_trichotomy j.val j'.val with h|h|h
      · have:=sj j j' h;omega
      · exact h
      · have:=sj j' j h;omega
    have z:=sep 0
    simp at z
    fin_cases i <;> fin_cases i' <;> simp at eq <;> ext <;> dsimp <;> omega
  · simp only [Nat.one_mul,Nat.zero_mul,Nat.add_zero,←te,Nat.add_comm d D]
    rw [Nat.mul_comm _ r]
    exact Nat.lt_mul_div_succ _ rp
  · simpa using ct

private theorem widen51 {m b:ℕ} (w:Witness S m) (le:m≤b):Witness S b:=by
  obtain ⟨r,rp,q,qn,qd,h⟩:=w
  exact ⟨r,rp,q,qn,qd.trans_le (Nat.mul_le_mul_right r (by omega)),h⟩

private def try51 (D d y c M n r:ℕ):ℕ:=
  let k:=r*c/(2*(n+1)-r)
  if 0<r ∧ r≤128 ∧ M+k<y ∧ (c+k+1)*r<2*(n+1)*(k+1) then
    max k ((D+d+n*y+k)/r)
  else M

private theorem lift51 {P D:ℕ} {h l:K[X]} (f:Frame S P D h l p)
    (many:Many51 S) {q d y M:ℕ} (de:S.e.natDegree=d) (qe:max d p.natDegree=q)
    (ye:S.U.natDegree=y) (pl:128≤P) (w:Witness S M) (n r:ℕ):
    Witness S (try51 D d y (d+q) M n r):=by
  unfold try51
  dsimp only
  split
  · next cond =>
    obtain ⟨rp,rl,gap,ct⟩:=cond
    apply boost51 f many w (d+q) n _ r _ (by omega) rp (by omega)
      (by rw [ye];exact gap) (le_max_left _ _) _ ct
    rw [de,ye]
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_right r (Nat.add_le_add (le_max_right _ _) (le_refl 1)))
    rw [Nat.mul_comm _ r]
    exact Nat.lt_mul_div_succ _ rp
  · exact w

private def plan51 (P q d:ℕ):ℕ:=
  let tab:List (List ℕ):=if P=256 then
    [[0],[0,0],[0,31,819],[815,815,819,815],[0,815,815,815,815],
     [815,349991,815,815,815,815],[210725,815,807,245543,815,815,815],
     [815,805,773,807,807,815,815,815],[0,815,805,805,807,807,815,815,815],
     [175907,175907,175907,141091,141091,141091,807,815,815,815],
     [803,771,175907,175907,175907,175907,175907,175907,815,815,815],
     [815,803,803,803,803,803,771,175907,807,815,815,815],
     [815,815,803,803,803,803,803,106275,106275,106275,815,815,815]]
    else [[0],[0,815],[0,807,815],[815,803,803,815],[0,815,803,803,0]]
  (tab.getD q []).getD d 0

private def ok51 (P D q d y B:ℕ):Prop:=
  let z:=plan51 P q d
  let n:=z%32
  let r:=(256*(n+1)-1)/(128+(d+q))
  let T:=y-P*d
  let n' :=z/32%32
  let M:=(D+d+n*y+127)/r
  let v:=try51 D d y (d+q) M (z/32768) (z/1024%32)
  128≤T ∧ (∀i:Fin (n+1),i.val*T+128≤D ∨ D+128≤ i.val*T) ∧
    0<r ∧ r≤P ∧ (d+q+128)*r<2*(n+1)*128 ∧ try51 D d y (d+q) v n' (2*n')≤B

private instance (P D q d y B:ℕ):Decidable (ok51 P D q d y B):=by
  unfold ok51
  dsimp only
  infer_instance

private theorem plan_ok51 {P D:ℕ} {h l:K[X]} (f:Frame S P D h l p)
    (many:Many51 S) {q d y B:ℕ} (de:S.e.natDegree=d) (qe:max d p.natDegree=q)
    (ye:S.U.natDegree=y) (pl:128≤P) (ok:ok51 P D q d y B):Witness S B:=by
  unfold ok51 at ok
  dsimp only at ok
  obtain ⟨lo,sep,rp,rl,ct,fin⟩:=ok
  have w:=manyGrid51 f de qe ye _ _ _ (by omega) lo sep rp rl ct
  let z:=plan51 P q d
  have w':=lift51 f many de qe ye pl w (z/32768) (z/1024%32)
  exact widen51 (lift51 f many de qe ye pl w' (z/32%32) (2*(z/32%32))) fin

private theorem table6 : ∀ q:Fin 13,∀ d:Fin (q.val+1),
    let y:=256*q.val+(if d.val=q.val then 128 else 0)
    y≤400 ∨ (d.val=0 ∧ (y=512 ∨ y=1024 ∨ y=2048)) ∨
      ok51 256 8192 q.val d.val y ((y+400)/2):=by
  intro q
  fin_cases q <;> decide +kernel

private theorem table7 : ∀ q:Fin 5,∀ d:Fin (q.val+1),
    let y:=512*q.val+(if d.val=q.val then 256 else 0)
    y=2304 ∨ (d.val=0 ∧ (y=256 ∨ y=512 ∨ y=1024 ∨ y=2048)) ∨
      ok51 512 4096 q.val d.val y ((y+200)/2):=by
  intro q
  fin_cases q <;> decide +kernel

def Bot651:Prop:=∀ {S:Source K} {p:K[X]},Frame S 256 8192 (hi51 6) (lo51 6) p →
    S.e.natDegree=0 → (S.U.natDegree=512 ∨ S.U.natDegree=1024 ∨ S.U.natDegree=2048) →
    Witness S ((S.U.natDegree+400)/2)

theorem route64 (ne:Mixed51) (bot:Bot651) (f:Frame S 256 8192 (hi51 6) (lo51 6) p)
    (many:Many51 S) (b:S.U.natDegree≤9344):
    Witness S ((S.U.natDegree+400)/2):=by
  let q:=max S.e.natDegree p.natDegree
  let d:=S.e.natDegree
  let y:=S.U.natDegree
  let c:=d+q
  have a:d≤q:=le_max_left _ _
  have t:y=max (256*d+128) (256*p.natDegree):=f.top
  have z:y=256*q ∨ (q=d ∧ y=256*q+128):=q_top51 f (by decide)
  by_cases sm:q<13
  · have ye:y=256*q+(if d=q then 128 else 0):=by split <;> omega
    have cert:=table6 ⟨q,sm⟩ ⟨d,Nat.lt_succ_of_le a⟩
    dsimp only at cert
    rw [←ye] at cert
    rcases cert with dir|⟨ed,ys⟩|ok
    · exact f.witness (f.direct _ (by omega))
    · exact bot f ed ys
    · exact plan_ok51 f many rfl rfl rfl (by decide) ok
  have w:Witness S (256*((32+2*q)/5)+384+d):=by
    apply mixed_bound51 ne (j:=6) (by decide) f ((32+2*q)/5) q _ rfl
    all_goals norm_num [limit51] <;> omega
  have v:Witness S ((8192+d+4*y+4*c)/8):=by
    apply boost51 f many w c 4 (4*c) 8 _ <;> try omega
    by_cases a:q=13 <;> by_cases b:q=14 <;> omega
  apply boost51 f many v c 25 (25*c) 50 _ <;> omega

def Bot751:Prop:=∀ {S:Source K} {p:K[X]},Frame S 512 4096 (hi51 7) (lo51 7) p →
    S.e.natDegree=0 → (S.U.natDegree=256 ∨ S.U.natDegree=512 ∨ S.U.natDegree=1024 ∨ S.U.natDegree=2048) →
    Witness S ((S.U.natDegree+200)/2)

theorem route128 (ne:Mixed51) (bot:Bot751) (f:Frame S 512 4096 (hi51 7) (lo51 7) p)
    (many:Many51 S) (b:S.U.natDegree≤6400):
    Witness S ((S.U.natDegree+200)/2):=by
  let q:=max S.e.natDegree p.natDegree
  let d:=S.e.natDegree
  let y:=S.U.natDegree
  let c:=d+q
  have a:d≤q:=le_max_left _ _
  have t:y=max (512*d+256) (512*p.natDegree):=f.top
  have z:y=512*q ∨ (q=d ∧ y=512*q+256):=q_top51 f (by decide)
  by_cases sm:q<5
  · have ye:y=512*q+(if d=q then 256 else 0):=by split <;> omega
    have cert:=table7 ⟨q,sm⟩ ⟨d,Nat.lt_succ_of_le a⟩
    dsimp only at cert
    rw [←ye] at cert
    rcases cert with dir|⟨ed,ys⟩|ok
    · have jd:=f.jd
      have w:=f.witness (f.smallSquare 8 24 2142 (by omega) (by omega)
        (by omega) (by decide) (by omega) (by decide))
      have v:=boost51 f many w 8 4 32 8 1668 (by omega) (by decide)
        (by decide) (by omega) (by decide) (by omega) (by decide)
      apply boost51 f many v 8 25 200 50 _ <;> omega
    · exact bot f ed ys
    · exact plan_ok51 f many rfl rfl rfl (by decide) ok
  have w:Witness S (512*((8+2*q)/5)+768+d):=by
    apply mixed_bound51 ne (j:=7) (by decide) f ((8+2*q)/5) q _ rfl
    all_goals norm_num [limit51] <;> omega
  have v:Witness S ((4096+d+4*y+4*c)/8):=by
    apply boost51 f many w c 4 (4*c) 8 _ <;> try omega
    by_cases a:q=5 <;> omega
  apply boost51 f many v c 25 (25*c) 50 _ <;> omega

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
