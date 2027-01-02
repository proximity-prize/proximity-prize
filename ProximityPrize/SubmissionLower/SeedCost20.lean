import ProximityPrize.SubmissionLower.JointPack6
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
namespace ahk.hJ4.kvQ.kBO.QuickJoint20
open kBP kBN

private def seedRule20 (n : Nat) := 1 <<< (n.log2/2)

private theorem stepRule20 {n m r s x y : Nat}
    (hL : m ≤ n → n < r → x = seedRule20 n)
    (hR : r ≤ n → n < s → y = seedRule20 n)
    (a : m ≤ n) (b : n < s) :
    (bif Nat.ble r n then y else x) = seedRule20 n := by
  cases e : Nat.ble r n
  · exact hL a (Nat.lt_of_not_ge (by intro h; rw [Nat.ble_eq_true_of_le h] at e; contradiction))
  · exact hR (Nat.le_of_ble_eq_true e) b

private theorem singleRule20 (n k : Nat)
    (a : 2^(k+k) ≤ n) (b : n < 2^(k+k+2)) : 1 <<< k = seedRule20 n := by
  have hn : n ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le a)
  have h := (Nat.le_log2 hn).mpr a
  have t := (Nat.log2_lt hn).mpr b
  unfold seedRule20
  rw [show n.log2/2 = k by omega]

private theorem firstRule20 (n : Nat) (_ : 0 ≤ n) (b : n < 4) : 1 = seedRule20 n := by
  interval_cases n <;> rfl

private def seedJoint20 (n : Nat) :=
  bif Nat.ble 18446744073709551616 n then seedRule20 n else (bif Nat.ble 4294967296 n then
           (bif Nat.ble 281474976710656 n then
          (bif Nat.ble 72057594037927936 n then
         (bif Nat.ble 1152921504606846976 n then
        (bif Nat.ble 4611686018427387904 n then
       2147483648 else 1073741824) else (bif Nat.ble 288230376151711744 n then
       536870912 else 268435456)) else (bif Nat.ble 4503599627370496 n then
        (bif Nat.ble 18014398509481984 n then
       134217728 else 67108864) else (bif Nat.ble 1125899906842624 n then
       33554432 else 16777216))) else (bif Nat.ble 1099511627776 n then
         (bif Nat.ble 17592186044416 n then
        (bif Nat.ble 70368744177664 n then
       8388608 else 4194304) else (bif Nat.ble 4398046511104 n then
       2097152 else 1048576)) else (bif Nat.ble 68719476736 n then
        (bif Nat.ble 274877906944 n then
       524288 else 262144) else (bif Nat.ble 17179869184 n then
       131072 else 65536)))) else (bif Nat.ble 65536 n then
          (bif Nat.ble 16777216 n then
         (bif Nat.ble 268435456 n then
        (bif Nat.ble 1073741824 n then
       32768 else 16384) else (bif Nat.ble 67108864 n then
       8192 else 4096)) else (bif Nat.ble 1048576 n then
        (bif Nat.ble 4194304 n then
       2048 else 1024) else (bif Nat.ble 262144 n then
       512 else 256))) else (bif Nat.ble 256 n then
         (bif Nat.ble 4096 n then
        (bif Nat.ble 16384 n then
       128 else 64) else (bif Nat.ble 1024 n then
       32 else 16)) else (bif Nat.ble 16 n then
        (bif Nat.ble 64 n then
       8 else 4) else (bif Nat.ble 4 n then
       2 else 1)))))

private theorem seedJoint20_eq (n : Nat) : seedJoint20 n = seedRule20 n := by
  unfold seedJoint20
  cases e : Nat.ble 18446744073709551616 n
  · have h : n < 18446744073709551616 := Nat.lt_of_not_ge (by
      intro h; rw [Nat.ble_eq_true_of_le h] at e; contradiction)
    exact (stepRule20 (r:=4294967296) (stepRule20 (r:=65536) (stepRule20 (r:=256) (stepRule20 (r:=16) (stepRule20 (r:=4) (firstRule20 n)
      (singleRule20 n 1))
      (stepRule20 (r:=64) (singleRule20 n 2)
      (singleRule20 n 3)))
      (stepRule20 (r:=4096) (stepRule20 (r:=1024) (singleRule20 n 4)
      (singleRule20 n 5))
      (stepRule20 (r:=16384) (singleRule20 n 6)
      (singleRule20 n 7))))
      (stepRule20 (r:=16777216) (stepRule20 (r:=1048576) (stepRule20 (r:=262144) (singleRule20 n 8)
      (singleRule20 n 9))
      (stepRule20 (r:=4194304) (singleRule20 n 10)
      (singleRule20 n 11)))
      (stepRule20 (r:=268435456) (stepRule20 (r:=67108864) (singleRule20 n 12)
      (singleRule20 n 13))
      (stepRule20 (r:=1073741824) (singleRule20 n 14)
      (singleRule20 n 15)))))
      (stepRule20 (r:=281474976710656) (stepRule20 (r:=1099511627776) (stepRule20 (r:=68719476736) (stepRule20 (r:=17179869184) (singleRule20 n 16)
      (singleRule20 n 17))
      (stepRule20 (r:=274877906944) (singleRule20 n 18)
      (singleRule20 n 19)))
      (stepRule20 (r:=17592186044416) (stepRule20 (r:=4398046511104) (singleRule20 n 20)
      (singleRule20 n 21))
      (stepRule20 (r:=70368744177664) (singleRule20 n 22)
      (singleRule20 n 23))))
      (stepRule20 (r:=72057594037927936) (stepRule20 (r:=4503599627370496) (stepRule20 (r:=1125899906842624) (singleRule20 n 24)
      (singleRule20 n 25))
      (stepRule20 (r:=18014398509481984) (singleRule20 n 26)
      (singleRule20 n 27)))
      (stepRule20 (r:=1152921504606846976) (stepRule20 (r:=288230376151711744) (singleRule20 n 28)
      (singleRule20 n 29))
      (stepRule20 (r:=4611686018427387904) (singleRule20 n 30)
      (singleRule20 n 31)))))) (Nat.zero_le n) h
  · rfl

private def squareJoint20 (n : Nat) : Nat :=
  let h := seedJoint20 n
  let q := (h + min (2*h) (n/h)) / 2
  let x := (q + n/q)/2
  let y := (x + n/x)/2
  let z := (y + n/y)/2
  min z (n/z)

private theorem squareJoint20_eq (n : Nat) : squareJoint20 n = Root.radical n := by
  simp only [squareJoint20,Root.radical,seedJoint20_eq,seedRule20]

private def vertexJoint20 (r : Root) (x d : Nat) : Point :=
  let a := r.value x
  let D := max d (kcV (a*a*a*scale) r.prod)
  ⟨x,squareJoint20 (x*D),D,a⟩

theorem vertexJoint20_eq (r : Root) (x d : Nat) :
    vertexJoint20 r x d = r.vertex x d := by
  simp only [vertexJoint20,Root.vertex,squareJoint20_eq]

private def ordinateJoint20 (p : kvQ) (v : Vector) (t j w d : ℕ) : Point :=
  vertexJoint20 (form p v t j) (w%4096*32768) d

theorem ordinateJoint20_eq (p : kvQ) (v : Vector) (t j w d : ℕ) :
    ordinateJoint20 p v t j w d = (form p v t j).vertex (w%4096*32768) d :=
  vertexJoint20_eq _ _ _

def activeJoint20 (p : kvQ) (a b l m w : ℕ) : aB3 :=
  let v := vector p a b l m (w%64)
  let x := ordinateJoint20 p v a (l+1) (w >>> 6) 0
  let y := ordinateJoint20 p v a m (w >>> 18) x.D
  let z := ordinateJoint20 p v b (l+1) (w >>> 30) 0
  let t := ordinateJoint20 p v b m (w >>> 42) z.D
  ⟨v.f,scale,v.c,v.w,v.ρ,x,y,z,t⟩


theorem activeJoint20_eq (p : kvQ) (a b l m w : ℕ) :
    activeJoint20 p a b l m w = kBP.active p a b l m w := by
  simp only [activeJoint20,kBP.active,ordinateJoint20_eq,kBP.ordinate]

private def initialJoint20 (p : kvQ) (t : ℕ) : hOb :=
  let A := p.lo*t*t*min t p.δ*(t+170000)/(200*p.δ*scale)
  let aAL := fun h => A*scale*scale /
    ((2*t+510000)*scale*scale+170000*h*h-(t+510000)*h*scale)
  let h := aAL (aAL (aAL 0))
  let x := scale-(h-1)
  let r := kcV (x^3) (scale*scale)
  .pre (x*x/scale) r (squareJoint20 (squareJoint20 (r*scale^3)))


private theorem initialJoint20_eq (p : kvQ) (t : ℕ) :
   initialJoint20 p t = kBP.initial p t := by
  simp only [initialJoint20,kBP.initial,squareJoint20_eq]



private def review (p : kvQ) (a b n f : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,m => decide (m=0 ∨ 0<a ∧ p.Zero a m)
  | i+1,w,M =>
    let l := f+(672-f)*i/n
    let m := f+(672-f)*(i+1)/n
    decide (l<m ∧ m=M) &&
      (if w%2=0 then review p a b n f i (w >>> 1) l else
       cfx (activeJoint20 p a b l m (w >>> 1)) a b p l m && review p a b n f i (w >>> 55) l)

private theorem one {p : kvQ} {a b l m : ℕ} {g : aB3} {xs : List (ℕ × aB3)}
    (hl : l < m) (hg : g.good a b p.s p.δ p.lo p.z p.a p.T l m=true)
    (h : ∀ c d, (kDZ xs l).1 ≤ c → (kDZ xs l).2 ≤ d → fits p a b xs l c d = true)
    (c d : ℕ) (hc : (kDZ ((l,g)::xs) m).1 ≤ c) (hd : (kDZ ((l,g)::xs) m).2 ≤ d) :
    fits p a b ((l,g)::xs) m c d = true := by
  simp only [kDZ] at hc hd
  rw [fits,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨hl,(Nat.le_add_right _ _).trans hc,(Nat.le_add_right _ _).trans hd⟩,hg⟩,
    h _ _ (by omega) (by omega)⟩

private theorem kEm {p : kvQ} (hp : p.amg) {a b n f i w M : ℕ}
    (h : review p a b n f i w M = true) (c d : ℕ)
    (hc : (kDZ (dOq p a b n f i w) M).1 ≤ c)
    (hd : (kDZ (dOq p a b n f i w) M).2 ≤ d) :
    fits p a b (dOq p a b n f i w) M c d = true := by
  induction i generalizing w M c d with
  | zero => exact h
  | succ i ih =>
    simp only [review,activeJoint20_eq,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨hlt,rfl⟩,h⟩ := h
    by_cases hw : w%2=0
    · simp only [dOq,if_pos hw] at hc hd ⊢
      rw [if_pos hw] at h
      exact one hlt (kDl hp) (ih h) c d hc hd
    · simp only [dOq,if_neg hw] at hc hd ⊢
      rw [if_neg hw,Bool.and_eq_true] at h
      exact one hlt (kDg hp h.1) (ih h.2) c d hc hd

private theorem d3y {p : kvQ} (hp : p.amg) {a w : ℕ}
    (h : review p a (kBP.upper w) ((w >>> 28)%64) (fsv p a) ((w >>> 28)%64) (w >>> 34) 672=true) :
    hOb.test p a (kBP.upper w) (kBP.aha p a w)=true := by
  simp only [kBP.aha,hOb.test,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨le_max_right _ _,kEm hp h _ _ (le_max_left _ _) le_rfl⟩

private def finish (p : kvQ) : List ℕ → ℕ → ℕ → Bool
  | [],x,_ => decide (0<x ∧ p.Zero x 672)
  | w::ws,x,b =>
    let y := kBP.upper w
    let n := (w >>> 28)%64
    let a := hOb.cost x y (kBP.aha p x w)
    decide (x<y ∧ a≤b) && review p x y n (fsv p x) n (w >>> 34) 672 &&
      finish p ws y (b-a)

private theorem kEl {p : kvQ} (hp : p.amg) {xs : List ℕ} {x b : ℕ}
    (h : finish p xs x b = true) : kBP.tail p xs x b = true := by
  induction xs generalizing x b with
  | nil => exact h
  | cons w ws ih =>
    simp only [finish,Bool.and_eq_true] at h
    rw [kBP.tail,Bool.and_eq_true,Bool.and_eq_true]
    exact ⟨⟨h.1.1,d3y hp h.1.2⟩,ih h.2⟩

private def hHU (p : kvQ) (g : kBP.aAv) : ℕ → ℕ → ℕ → Bool
  | i,0,b => finish p g.hints (kBP.edge g i) b
  | i,k+1,b =>
    let x := kBP.edge g i
    let y := kBP.edge g (i+1)
    let f := initialJoint20 p x
    let a := hOb.cost x y f
    decide (x<y ∧ a≤b) && hOb.test p x y f && hHU p g (i+1) k (b-a)

def verify (p : kvQ) (g : kBP.aAv) (M : ℕ) : Bool :=
  let x := kBP.edge g 0
  let b := M*den - ((215000+x)*den+1)
  decide ((215000+x)*den+b < M*den) && hHU p g 0 g.count b

private theorem kEk {p : kvQ} (hp : p.amg) {g : kBP.aAv} {i k b : ℕ}
    (h : hHU p g i k b = true) : kBP.bfx p g i k b = true := by
  induction k generalizing i b with
  | zero => exact kEl hp h
  | succ k ih =>
    simp only [hHU,initialJoint20_eq,Bool.and_eq_true] at h
    simp only [kBP.bfx,Bool.and_eq_true]
    exact ⟨h.1,ih h.2⟩

theorem kBT {p : kvQ} (hp : p.amg) {g : kBP.aAv} {M : ℕ}
    (h : verify p g M=true) : kBP.test p g M=true := by
  simp only [verify,kBP.test,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,kEk hp h.2⟩
end ahk.hJ4.kvQ.kBO.QuickJoint20

noncomputable section
namespace ahk.hJ4.khP
def swiftJoint20 (p : kvQ) (x : ℕ) (hp : p.amg) (hl : 0 < p.lo)
    (ht : kvQ.kBO.QuickJoint20.verify p (kC1 p x) 11168834=true) : aai :=
  ⟨11168834,p,hp,hl,fun L v w => kvQ.kBO.kBP.aPM (g:=kC1 p x) L v w hp (kvQ.kBO.QuickJoint20.kBT hp ht)⟩

end ahk.hJ4.khP
end
