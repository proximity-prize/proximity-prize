import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.CV.aFb
open Lean (RArray)
open Int.Internal.Linear
structure aug where
 pos:Nat
 neg:Nat
 rad:Nat
def aug.read (u:aug):Code:=
 ⟨(u.pos:ℤ) - u.neg,Int.ofNat u.rad⟩

def b1Q (u:aug):Bool:=
 Nat.ble (Nat.succ u.neg) u.pos &&
 Nat.ble (Nat.succ (Nat.add u.rad u.pos)) (Nat.add u.neg 1208925819614629174706176)
def aug.zero:aug:= ⟨0,0,0⟩

def aug.plus (u v:aug):aug:=
 ⟨Nat.add u.pos v.pos,Nat.add u.neg v.neg,Nat.add u.rad v.rad⟩
def aug.minus (u v:aug):aug:=
 ⟨Nat.add u.pos v.neg,Nat.add u.neg v.pos,Nat.add u.rad v.rad⟩
def aug.times (c:Nat) (u:aug):aug:=
 ⟨Nat.mul c u.pos,Nat.mul c u.neg,Nat.mul c u.rad⟩
def aug.scale:Int->aug->aug
 | .ofNat n,u => u.times n
 | .negSucc n,u => (aug.mk u.neg u.pos u.rad).times (Nat.succ n)
def aug.constant (x:Int):aug:=
 ⟨x.toNat,(Int.neg x).toNat,x.natAbs⟩
def aug.iCJ (i:Nat):aug:=
 ⟨Nat.shiftLeft 1 (Nat.mul 80 (Nat.succ i)),0,1⟩
noncomputable def b7d:Expr->aug:=
 Expr.rec (motive:= fun _ => aug) aug.constant aug.iCJ
  (fun _ _ x y => x.plus y) (fun _ _ x y => x.minus y) (fun _ x => aug.scale (-1) x)
  (fun k _ x => aug.scale k x) (fun _ k x => aug.scale k x)
noncomputable def bgE:jE->aug
 | .le a b => (b7d a).minus (b7d b)
 | .lt a b => ((b7d a).plus (aug.constant 1)).minus (b7d b)
 | _ => aug.zero
def kgA (m:Nat) (x y:aug):aug:= (x.times m).plus y
noncomputable def Gg (g:axD) (i:Nat):aug:=
 Nat.casesOn (motive:= fun _ => aug) i (bgE (project false (g 0)))
  (fun j => bgE (project false (g (Nat.succ j))))
noncomputable def pay (g:axD) (d b:Nat):Nat->Nat->Nat->aug:=
 Nat.rec (motive:= fun _ => Nat->Nat->aug) (fun _ _ => aug.zero)
  (fun _ a c k =>
   let e:= Nat.add c (Nat.mod k (Nat.shiftLeft 1 d))
   let w:= Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d
   kgA w (Gg g e) (a (Nat.succ e) (Nat.shiftRight k b)))

inductive Tree where
 | s (d b n k:Nat)
 | d (i:Nat) (p q:Tree)
noncomputable def dCP (g:axD):Tree->Bool
 | .s d b n k => b1Q (pay g d b n 0 k)
 | .d i p q => dCP (follow g i false) p && dCP (follow g i true) q

noncomputable def fc {α:Type} (x:Nat) (f:Nat→α):α:=Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x
lemma fce {α:Type} (x:Nat) (f:Nat→α):fc x f = f x:=by cases x<;>rfl
noncomputable def rk (f:jE) (c:aug->Bool):Bool:=
 jE.casesOn (motive:=fun _ => Bool) f (fun a b => c ((b7d a).minus (b7d b)))
  (fun a b => c (((b7d a).plus (aug.constant 1)).minus (b7d b))) (fun _ _ => c aug.zero) (fun p _ => c (bgE p))
lemma rke (f:jE) (c:aug->Bool):rk f c = c (bgE (project false f)):=by cases f<;>rfl
noncomputable def pZ (g:axD) (d b:Nat):Nat->Nat->Nat->(Nat->Nat->Nat->Bool)->Bool:=
 Nat.rec (motive:=fun _ => Nat->Nat->(Nat->Nat->Nat->Bool)->Bool) (fun _ _ c => c 0 0 0)
  (fun _ a e k c => fc (Nat.add e (Nat.mod k (Nat.shiftLeft 1 d))) fun r => rk (g r) fun u =>
   aug.rec (motive:=fun _ => Bool) (fun p n q => a (Nat.succ r) (Nat.shiftRight k b) fun P N R =>
    c (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) p) P) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) n) N) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) q) R)) u)
lemma pZe (g:axD) (d b n:Nat):∀ pos k c,pZ g d b n pos k c =
   c (pay g d b n pos k).pos (pay g d b n pos k).neg (pay g d b n pos k).rad:=by
 induction n with
 | zero => exact fun _ _ _ => rfl
 | succ n x =>
   intro pos k c
   change (fc (Nat.add pos (Nat.mod k (Nat.shiftLeft 1 d))) fun r => rk (g r) fun u =>
    aug.rec (motive:=fun _ => Bool) (fun p a q => pZ g d b n (Nat.succ r) (Nat.shiftRight k b) fun P N R =>
     c (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) p) P) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) a) N) (Nat.add (Nat.mul (Nat.shiftRight (Nat.mod k (Nat.shiftLeft 1 b)) d) q) R)) u) = _
   have e:∀ r,bgE (project false (g r)) = Gg g r:=fun r => by cases r<;>rfl
   simp only[fce,rke,x,e];rfl
def nb (m r:Nat):Bool:=Nat.beq (Nat.land 1 (Nat.shiftRight m r)) 0
lemma nbt (m r:Nat):nb m r = true↔m.testBit r = false:=by
 unfold nb Nat.testBit
 change (Nat.beq (1 &&& m >>> r) 0 = true)↔_
 simp
lemma nbl {m i r:Nat} (c:nb (Nat.lor m (Nat.shiftLeft 1 i)) r = true):r ≠ i/\nb m r = true:=by
 rw[nbt] at c ⊢
 change (m ||| 1 <<< i).testBit r = false at c
 rw[Nat.testBit_or,Bool.or_eq_false_iff] at c
 refine⟨?_,c.1⟩
 rintro rfl
 simp[Nat.one_shiftLeft] at c
noncomputable def aM (g:axD):Tree->axD->Nat->Bool:=
 Tree.rec (fun d b n k G m => fc d fun d => fc b fun b => fc k fun k =>
   pZ (fun r => @Bool.rec (fun _ => jE) (G r) (g r) (nb m r)) d b n 0 k fun P N R => b1Q ⟨P,N,R⟩)
  (fun i _ _ x y G m => fc i fun i => fc (Nat.lor m (Nat.shiftLeft 1 i)) fun m => x (follow G i false) m && y (follow G i true) m)
lemma aMe (g:axD) (p:Tree):∀ G m,(∀ r,nb m r = true->G r = g r)->aM g p G m = dCP G p:=by
 induction p with
 | s d b n k =>
   intro G m H
   change (fc d fun d => fc b fun b => fc k fun k =>
     pZ (fun r => @Bool.rec (fun _ => jE) (G r) (g r) (nb m r)) d b n 0 k fun P N R => b1Q ⟨P,N,R⟩) = _
   have e:(fun r => @Bool.rec (fun _ => jE) (G r) (g r) (nb m r)) = G:=by
    funext r
    cases c:nb m r
    · rfl
    · exact(H r c).symm
   rw[fce,fce,fce,pZe,e];rfl
 | d i p q x y =>
   intro G m H
   have K (s:Bool):∀ r,nb (Nat.lor m (Nat.shiftLeft 1 i)) r = true->follow G i s r = g r:=by
    intro r c
    obtain⟨u,v⟩:=nbl c
    unfold follow
    cases e:Nat.beq r i
    · exact H r v
    · exact(u (Nat.eq_of_beq_eq_true e)).elim
   change (fc i fun i => fc (Nat.lor m (Nat.shiftLeft 1 i)) fun m => aM g p (follow G i false) m && aM g q (follow G i true) m) = _
   rw[fce,fce,x _ _ (K false),y _ _ (K true)];rfl
noncomputable instance {g:axD} {p:Tree}:Decidable (dCP g p = true):=
 if h:aM g p g 0 = true then isTrue (aMe g p g 0 (fun _ _ => rfl)▸h) else instDecidableEqBool _ _
end ProximityPrize.SubmissionBinaryLower.CV.aFb
-- AG_BIN2_P6_GAP_REPAIR77_V5
namespace ProximityPrize.SubmissionBinaryLower.CV.Eg
open Lean (RArray)
open Int.Internal.Linear
open CV (jE seen present)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
noncomputable section

abbrev b2 {α:Type} (i:Nat) (x0 x1:α):RArray α:=
  .branch (Nat.add i 1) (.leaf x0) (.leaf x1)
abbrev b4 {α:Type} (i:Nat) (x0 x1 x2 x3:α):RArray α:=
  .branch (Nat.add i 2) (b2 i x0 x1) (b2 (Nat.add i 2) x2 x3)
abbrev b8 {α:Type} (i:Nat) (x0 x1 x2 x3 x4 x5 x6 x7:α):RArray α:=
  .branch (Nat.add i 4) (b4 i x0 x1 x2 x3) (b4 (Nat.add i 4) x4 x5 x6 x7)
abbrev b16 {α:Type} (i:Nat) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:α):RArray α:=
  .branch (Nat.add i 8) (b8 i x0 x1 x2 x3 x4 x5 x6 x7) (b8 (Nat.add i 8) x8 x9 x10 x11 x12 x13 x14 x15)

private def fc {α:Type} (x:Nat) (f:Nat → α):α:=
  @Nat.rec (fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) x

private def h0 {α:Type} (x y z:Nat) (f:Nat->Nat->Nat → α):α:=
  fc x fun a => fc y fun b => fc z fun c => f a b c

def B32:Nat:= 4294967296
def H32:Nat:= 2147483648
def M32:Nat:= 4294967295

structure N3 where
  p:Nat
  n:Nat
  r:Nat

structure OB where
  neg:Bool
  mag:Nat
  rad:Nat

inductive Ck where
  | atom (v:OB)
  | alt (l r:Ck)
  | both (l r:Ck)

def aqL (e:Expr):N3:=
  @Expr.rec (fun _ => N3)
    (fun k => @Int.casesOn (fun _ => N3) k
      (fun m => ⟨m,0,m⟩)
      (fun m => let g:= Nat.succ m;⟨0,g,g⟩))
    (fun i => ⟨Nat.shiftLeft 1 (Nat.mul 32 (Nat.succ i)),0,1⟩)
    (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun d c f =>
      @N3.casesOn (fun _ => N3) b fun j h l =>
        ⟨Nat.add d j,Nat.add c h,Nat.add f l⟩)
    (fun _ _ a b => @N3.casesOn (fun _ => N3) a fun d c f =>
      @N3.casesOn (fun _ => N3) b fun j h l =>
        ⟨Nat.add d h,Nat.add c j,Nat.add f l⟩)
    (fun _ a => @N3.casesOn (fun _ => N3) a fun d c f => ⟨c,d,f⟩)
    (fun k _ a => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) a fun d c f => ⟨Nat.mul m d,Nat.mul m c,Nat.mul m f⟩)
      (fun m => let g:= Nat.succ m; @N3.casesOn (fun _ => N3) a fun d c f => ⟨Nat.mul g c,Nat.mul g d,Nat.mul g f⟩))
    (fun _ k a => @Int.casesOn (fun _ => N3) k
      (fun m => @N3.casesOn (fun _ => N3) a fun d c f => ⟨Nat.mul m d,Nat.mul m c,Nat.mul m f⟩)
      (fun m => let g:= Nat.succ m; @N3.casesOn (fun _ => N3) a fun d c f => ⟨Nat.mul g c,Nat.mul g d,Nat.mul g f⟩))
    e

def asx (p n r:Nat):OB:=
  @Bool.casesOn (fun _ => OB) (Nat.ble n p)
    ⟨true,Nat.sub n p,r⟩
    ⟨false,Nat.sub p n,r⟩

def fH8 (f:jE):Ck:=
  @jE.rec (fun _ => Ck)
    (fun a b =>
      @N3.casesOn (fun _ => Ck) (aqL a) fun d c e =>
      @N3.casesOn (fun _ => Ck) (aqL b) fun h g j =>
        .atom (asx (Nat.add d g) (Nat.add c h) (Nat.add e j)))
    (fun a b =>
      @N3.casesOn (fun _ => Ck) (aqL a) fun d c e =>
      @N3.casesOn (fun _ => Ck) (aqL b) fun h g j =>
        .atom (asx (Nat.succ (Nat.add d g)) (Nat.add c h) (Nat.succ (Nat.add e j))))
    (fun _ _ l r => .alt l r)
    (fun _ _ l r => .both l r)
    f

def aHg (t:RArray jE):RArray Ck:=
  @RArray.rec jE (fun _ => RArray Ck)
    (fun f => .leaf (fH8 f))
    (fun a _ _ l r => .branch a l r) t

def anp {α:Type} (t:RArray α) (i:Nat):α:=
  @RArray.rec α (fun _ => α)
    (fun x => x)
    (fun a _ _ l r => @Bool.casesOn (fun _ => α) (Nat.blt i a) r l) t

def aaB {α:Type} (t:RArray α) (i:Nat) (v:α):RArray α:=
  @RArray.rec α (fun _ => RArray α)
    (fun _ => .leaf v)
    (fun c a b l r => @Bool.casesOn (fun _ => RArray α) (Nat.blt i c)
      (.branch c a r) (.branch c l b)) t

def aa9 (s:Bool) (a:Ck):Ck:=
  @Ck.casesOn (fun _ => Ck) a
    (fun v => .atom v)
    (fun l r => @Bool.casesOn (fun _ => Ck) s l r)
    (fun l r => .both l r)

def aIG (s:Bool) (i:Nat) (t:RArray Ck):RArray Ck:=
  aaB t i (aa9 s (anp t i))

def ap9 (a:Ck):OB:=
  @Ck.casesOn (fun _ => OB) a
    (fun v => v)
    (fun _ _ => ⟨false,0,0⟩)
    (fun l _ =>
      @Ck.casesOn (fun _ => OB) l
        (fun v => v)
        (fun _ _ => ⟨false,0,0⟩)
        (fun _ _ => ⟨false,0,0⟩))

def bZT (p a r:Nat):Bool:=
  Nat.ble (Nat.add a 1) p && Nat.ble (Nat.add r p) (Nat.add a M32)

def fIa (a:Bool) (u v:Nat):Nat:=
  let b:= Nat.mul 32 (Nat.add v 1)
  let c:= Nat.land (Nat.shiftRight u (Nat.sub b 1)) 1
  let d:= Nat.add (Nat.land (Nat.shiftRight u b) M32) c
  @Bool.casesOn (fun _ => Nat) (Nat.beq d B32)
    (@Bool.casesOn (fun _ => Nat) (Nat.blt d H32)
      (Nat.add (Nat.shiftLeft (Nat.sub B32 d) 1) (@Bool.casesOn (fun _ => Nat) a 1 0))
      (Nat.add (Nat.shiftLeft d 1) (@Bool.casesOn (fun _ => Nat) a 0 1)))
    0

def epD (p a v e b:Nat) (k:Bool) (j:Nat):Nat:=
  let f:= Nat.blt p a
  let h:= @Bool.casesOn (fun _ => Nat) f (Nat.sub p a) (Nat.sub a p)
  let c:= fIa f h v
  @Bool.casesOn (fun _ => Nat) (Nat.beq b 1)
    (@Bool.casesOn (fun _ => Nat) (Nat.beq b 0)
      (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land c 1) e)
        (Nat.div (Nat.shiftRight c 1) b) 0)
      (let g:= fIa k j v
       let d:= Nat.shiftRight g 1
       @Bool.casesOn (fun _ => Nat) (Nat.beq d 0)
         (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land c 1) (Nat.land g 1))
           (Nat.div (Nat.shiftRight c 1) d) 0) 0))
    (@Bool.casesOn (fun _ => Nat) (Nat.beq (Nat.land c 1) e)
      (Nat.shiftRight c 1) 0)

def aNm (j:RArray Ck) (e f b:Nat):
    Nat->Nat->Nat->Nat->Nat->(Nat->Nat->Nat->Bool)->Bool:=
  @Nat.rec (fun _ => Nat->Nat->Nat->Nat->(Nat->Nat->Nat->Bool)->Bool)
    (fun _ _ _ _ _ => false)
    (fun _ n g p d r c =>
      @Bool.casesOn (fun _ => Bool) (Nat.blt g b)
        (let h:= Nat.land (Nat.shiftRight f (Nat.mul (Nat.sub g b) 21)) 2097151
         let k:= Nat.land h 511
         let v:= Nat.land (Nat.shiftRight h 9) 63
         let t:= Nat.land (Nat.shiftRight h 15) 1
         let l:= Nat.shiftRight h 16
         @OB.casesOn (fun _ => Bool) (ap9 (anp j k)) fun q m s =>
           let a:= epD p d v t l q m
           @Bool.casesOn (fun _ => Bool) q
             (h0 (Nat.add p (Nat.mul a m)) d (Nat.add r (Nat.mul a s)) c)
             (h0 p (Nat.add d (Nat.mul a m)) (Nat.add r (Nat.mul a s)) c))
        (let o:= Nat.land (Nat.shiftRight e (Nat.mul g 24)) 16777215
         n (Nat.land o 4095) p d r fun w u x =>
         n (Nat.shiftRight o 12) w u x c))

def a9b (u:Nat) (k:Nat->Nat->Bool):Bool:=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (k (Nat.land (Nat.shiftRight u 2) 4095) (Nat.shiftRight u 14))
      (k (Nat.add 64 (Nat.land (Nat.shiftRight u 2) 255)) (Nat.shiftRight u 10)))
    (k (Nat.land (Nat.shiftRight u 1) 63) (Nat.shiftRight u 7))

def a5J (f:RArray Ck) (c d b:Nat):
    Nat->Nat->Nat->Nat->Nat->(Nat->Bool)->Bool:=
  @Nat.rec (fun _ => Nat->Nat->Nat->Nat->(Nat->Bool)->Bool)
    (fun p e r u a => bZT p e r && a u)
    (fun _ h p e r u a =>
      a9b u fun g m =>
      aNm f c d b 32 g p e r fun k j l =>
      h k j l m a)

def bi6 (u:Nat) (k:Nat->Nat->Bool):Bool:=
  @Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 1) 0)
    (@Bool.casesOn (fun _ => Bool) (Nat.beq (Nat.land u 2) 0)
      (let b:= Nat.land (Nat.shiftRight u 2) 31
       let a:= Nat.shiftRight u 7
       k (Nat.add 1 (Nat.land a (Nat.sub (Nat.shiftLeft 1 b) 1))) (Nat.shiftRight a b))
      (k (Nat.add 2 (Nat.land (Nat.shiftRight u 2) 15)) (Nat.shiftRight u 6)))
    (k 1 (Nat.shiftRight u 1))

def aGc (f:RArray Ck) (d e b q:Nat):
    Nat->Nat->Nat->Nat->Nat->(Nat->Bool)->Bool:=
  @Nat.rec (fun _ => Nat->Nat->Nat->Nat->(Nat->Bool)->Bool)
    (fun p c r u a => a5J f d e b q p c r u a)
    (fun _ l p c r u a =>
      let g:= Nat.land u 511
      bi6 (Nat.shiftRight u 9) fun w m =>
      @OB.casesOn (fun _ => Bool) (ap9 (anp f g)) fun s n o =>
        @Bool.casesOn (fun _ => Bool) s
          (h0 (Nat.add p (Nat.mul w n)) c (Nat.add r (Nat.mul w o)) fun j h k => l j h k m a)
          (h0 p (Nat.add c (Nat.mul w n)) (Nat.add r (Nat.mul w o)) fun j h k => l j h k m a))

def bOU (d:RArray Ck) (b c a u:Nat) (cont:Nat->Bool):Bool:=
  aGc d b c a (Nat.land (Nat.shiftRight u 4) 63) (Nat.land u 15) 0 0 0 (Nat.shiftRight u 10) cont

def aAW (d e c:Nat) (k:RArray Nat):
    Nat->RArray Ck->Nat->(Nat->Bool)->Bool:=
  @Nat.rec (fun _ => RArray Ck->Nat->(Nat->Bool)->Bool)
    (fun _ _ _ => false)
    (fun _ j b u a =>
      let g:= Nat.land u 3
      let h:= Nat.shiftRight u 2
      @Bool.casesOn (fun _ => Bool) (Nat.beq g 0)
        (@Bool.casesOn (fun _ => Bool) (Nat.beq g 1)
          (bOU b d e c h a)
          (j b (anp k (Nat.land h 4095)) (fun _ => a (Nat.shiftRight h 12))))
        (let f:= Nat.land h 511
         j (aIG false f b) (Nat.shiftRight h 9) (fun l => j (aIG true f b) l a)))

inductive ah8 where
  | d (i:Nat) (l r:ah8)
  | c (u:Nat)

def eoC (b c a:Nat) (e:RArray Nat) (d:RArray Ck) (u:Nat):Bool:=
  aAW b c a e 256 d u (fun _ => true)

def dya (c d b:Nat) (g:RArray Nat):ah8->RArray Ck->Bool:=
  @ah8.rec (fun _ => RArray Ck->Bool)
    (fun i _ _ e f a => e (aIG false i a) && f (aIG true i a))
    (fun u a => eoC c d b g a u)

section Sound

private lemma h9 {α:Type} (x:Nat) (f:Nat → α):fc x f = f x:= by cases x <;> rfl
private lemma j5 {α:Type} (x y z:Nat) (f:Nat->Nat->Nat → α):h0 x y z f = f x y z:= by
  simp only[h0,h9]
private lemma y8 (a b:Nat):Nat.add a b = a + b:= rfl
private lemma z5 (a b:Nat):Nat.mul a b = a * b:= rfl
private lemma p9 (a b:Nat):Nat.sub a b = a - b:= rfl
private lemma j7 (k:Nat):Nat.shiftLeft 1 k = 2 ^ k:= by
  change 1 <<< k = 2 ^ k;rw[Nat.shiftLeft_eq,one_mul]

private def z1:List Int->List Int->List Int
  | [],ys => ys
  | x::xs,[] => x::xs
  | x::xs,y::ys => (x + y)::z1 xs ys

private def y2 (c:Int):List Int->List Int
  | [] => []
  | x::xs => c * x::y2 c xs

private def w5:Nat->List Int
  | 0 => [1]
  | n + 1 => 0::w5 n

private def anx (a:Context) (i:Nat):List Int->Int
  | [] => 0
  | c::cs => c * a.get i + anx a (i + 1) cs

private def aqn (a:Context):List Int->Int
  | [] => 0
  | c::cs => c + anx a 0 cs

private def aau (B:Int):List Int->Int
  | [] => 0
  | c::cs => c + B * aau B cs

private def aqb:List Int->Nat
  | [] => 0
  | c::cs => c.natAbs + aqb cs

private lemma j3 (a:Context): ∀ (i:Nat) (f g:List Int),
    anx a i (z1 f g) = anx a i f + anx a i g
  | _,[],g => by simp[z1,anx]
  | _,x::f,[] => by simp[z1,anx]
  | i,x::f,y::g => by simp only[z1,anx,j3 a (i + 1) f g];ring

private lemma z0 (a:Context): ∀ (f g:List Int),
    aqn a (z1 f g) = aqn a f + aqn a g
  | [],g => by simp[z1,aqn]
  | x::f,[] => by simp[z1,aqn]
  | x::f,y::g => by simp only[z1,aqn,j3];ring

private lemma p3 (a:Context) (c:Int): ∀ (i:Nat) (f:List Int),
    anx a i (y2 c f) = c * anx a i f
  | _,[] => by simp[y2,anx]
  | i,x::f => by simp only[y2,anx,p3 a c (i + 1) f];ring

private lemma y9 (a:Context) (c:Int): ∀ (f:List Int),
    aqn a (y2 c f) = c * aqn a f
  | [] => by simp[y2,aqn]
  | x::f => by simp only[y2,aqn,p3];ring

private lemma y7 (B:Int): ∀ (f g:List Int),
    aau B (z1 f g) = aau B f + aau B g
  | [],g => by simp[z1,aau]
  | x::f,[] => by simp[z1,aau]
  | x::f,y::g => by simp only[aau,z1,y7 B f g];ring

private lemma y4 (B c:Int): ∀ (f:List Int),
    aau B (y2 c f) = c * aau B f
  | [] => by simp[y2,aau]
  | x::f => by simp only[y2,aau,y4 B c f];ring

private lemma y5: ∀ (f g:List Int),aqb (z1 f g) ≤ aqb f + aqb g
  | [],g => by simp[z1,aqb]
  | x::f,[] => by simp[z1,aqb]
  | x::f,y::g => by
    have b:= y5 f g
    have a:(x + y).natAbs ≤ x.natAbs + y.natAbs:= Int.natAbs_add_le x y
    simp only[z1,aqb];omega

private lemma y3 (c:Int): ∀ (f:List Int),aqb (y2 c f) ≤ c.natAbs * aqb f
  | [] => by simp[y2,aqb]
  | x::f => by
    have a:= y3 c f
    simp only[y2,aqb,Int.natAbs_mul,Nat.mul_add];omega

private lemma p8 (a:Context): ∀ (i j:Nat),anx a i (w5 j) = a.get (i + j)
  | i,0 => by simp[w5,anx]
  | i,j + 1 => by
    simp only[w5,anx,zero_mul,zero_add,p8 a (i + 1) j]
    congr 1;omega

private lemma p4 (B:Int): ∀ (j:Nat),aau B (w5 j) = B ^ j
  | 0 => by simp[w5,aau]
  | j + 1 => by simp only[w5,aau,zero_add,p4 B j,pow_succ']

private lemma p0: ∀ (j:Nat),aqb (w5 j) = 1
  | 0 => by decide
  | j + 1 => by simp[w5,aqb,p0 j]

private lemma z6 (B:Int) (a:0 < B): ∀ (cs:List Int),
    (aqb cs:Int) < B->aau B cs = 0 → ∀ (ctx:Context) (i:Nat),anx ctx i cs = 0
  | [],_,_,_,_ => rfl
  | c::cs,hrad,hev,ctx,i => by
    simp only[aqb,Nat.cast_add] at hrad
    simp only[aau] at hev
    have f:aau B cs = 0:= by
      by_contra e
      have g:1 ≤ |aau B cs| := Int.one_le_abs e
      have j: |c| = (c.natAbs:Int):= Int.abs_eq_natAbs c
      have h:B ≤ |B * aau B cs| := by
        rw[abs_mul,abs_of_pos a]
        exact le_mul_of_one_le_right (le_of_lt a) g
      have b:B * aau B cs = -c:= by omega
      rw[b,abs_neg,j] at h
      omega
    have d:c = 0:= by rw[f,mul_zero,add_zero] at hev;exact hev
    have k:= z6 B a cs (by omega) f ctx (i + 1)
    simp only[anx,d,zero_mul,zero_add,k]

private def y0:Expr->List Int
  | .num k => [k]
  | .var i => 0::w5 i
  | .add a b => z1 (y0 a) (y0 b)
  | .sub a b => z1 (y0 a) (y2 (-1) (y0 b))
  | .neg a => y2 (-1) (y0 a)
  | .mulL c a => y2 c (y0 a)
  | .mulR a c => y2 c (y0 a)

private lemma bcG (d:Context): ∀ (e:Expr),aqn d (y0 e) = e.denote d
  | .num k => by simp[y0,aqn,anx,Expr.denote]
  | .var i => by simp[y0,aqn,Expr.denote,Var.denote,p8]
  | .add a b => by simp[y0,z0,bcG d a,bcG d b,Expr.denote]
  | .sub a b => by simp[y0,z0,y9,bcG d a,bcG d b,Expr.denote];ring
  | .neg a => by simp[y0,y9,bcG d a,Expr.denote]
  | .mulL c a => by simp[y0,y9,bcG d a,Expr.denote]
  | .mulR a c => by simp[y0,y9,bcG d a,Expr.denote];ring

private lemma y1: ∀ (e:Expr),
    aau (B32:Int) (y0 e) = ((aqL e).p:Int) - (aqL e).n ∧
    aqb (y0 e) ≤ (aqL e).r
  | .num k => by
    cases k with
    | ofNat m => simp[y0,aqL,aau,aqb]
    | negSucc m =>
      simp only[y0,aqL,aau,aqb,Int.negSucc_eq,Nat.succ_eq_add_one]
      constructor
      · push_cast;ring
      · have:(-(↑m + 1:Int)).natAbs = m + 1:= by omega
        omega
  | .var i => by
    simp only[y0,aqL,aau,p4,aqb,p0,z5,j7,Nat.succ_eq_add_one]
    constructor
    · simp only[Nat.cast_zero,sub_zero,zero_add,B32]
      have l:((4294967296:Nat):Int) = (2:Int) ^ 32:= by norm_num
      rw[l, ← pow_succ', ← pow_mul,mul_comm 32 (i + 1)]
      norm_cast
    · omega
  | .add a b => by
    obtain⟨d,f⟩ := y1 a
    obtain⟨h,j⟩ := y1 b
    refine⟨?_, ?_⟩
    · change aau _ (z1 (y0 a) (y0 b)) = ↑((aqL a).p + (aqL b).p) - ↑((aqL a).n + (aqL b).n)
      rw[y7,d,h];push_cast;ring
    · exact le_trans (y5 _ _) (Nat.add_le_add f j)
  | .sub a b => by
    obtain⟨d,f⟩ := y1 a
    obtain⟨h,j⟩ := y1 b
    refine⟨?_, ?_⟩
    · change aau _ (z1 (y0 a) (y2 (-1) (y0 b))) =
        ↑((aqL a).p + (aqL b).n) - ↑((aqL a).n + (aqL b).p)
      rw[y7,y4,d,h];push_cast;ring
    · change aqb (z1 (y0 a) (y2 (-1) (y0 b))) ≤ (aqL a).r + (aqL b).r
      have g:= y3 (-1) (y0 b)
      have q:= y5 (y0 a) (y2 (-1) (y0 b))
      simp only[Int.natAbs_neg,Int.natAbs_one,one_mul] at g;omega
  | .neg a => by
    obtain⟨d,f⟩ := y1 a
    refine⟨?_, ?_⟩
    · change aau _ (y2 (-1) (y0 a)) = ↑(aqL a).n - ↑(aqL a).p
      rw[y4,d];ring
    · have g:= y3 (-1) (y0 a)
      simp only[Int.natAbs_neg,Int.natAbs_one,one_mul] at g;exact le_trans g f
  | .mulL c a | .mulR a c => by
    obtain⟨d,f⟩ := y1 a
    cases c with
    | ofNat m =>
      refine⟨?_, ?_⟩
      · change aau _ (y2 (Int.ofNat m) (y0 a)) = ↑(m * (aqL a).p) - ↑(m * (aqL a).n)
        rw[y4,d];simp only[Int.ofNat_eq_natCast];push_cast;ring
      · have g:= y3 (Int.ofNat m) (y0 a)
        change aqb _ ≤ m * (aqL a).r
        simp only[Int.ofNat_eq_natCast,Int.natAbs_natCast] at g
        exact le_trans g (Nat.mul_le_mul_left m f)
    | negSucc m =>
      refine⟨?_, ?_⟩
      · change aau _ (y2 (Int.negSucc m) (y0 a)) = ↑((m + 1) * (aqL a).n) - ↑((m + 1) * (aqL a).p)
        rw[y4,d,Int.negSucc_eq];push_cast;ring
      · have g:= y3 (Int.negSucc m) (y0 a)
        change aqb _ ≤ (m + 1) * (aqL a).r
        have o:(Int.negSucc m).natAbs = m + 1:= rfl
        rw[o] at g
        exact le_trans g (Nat.mul_le_mul_left (m + 1) f)

def Tt (a:Context) (p n r:Nat):Prop:=
  ∃ cs:List Int,aqn a cs ≤ 0/\aau (B32:Int) cs = (p:Int) - n/\aqb cs ≤ r

def aoa (a:Context) (b:OB):Prop:=
  if b.neg then Tt a 0 b.mag b.rad else Tt a b.mag 0 b.rad

def abL (a:Context):Ck->Prop
  | .atom nc => aoa a nc
  | .alt l r => abL a l\/abL a r
  | .both l r => abL a l/\abL a r

def abX (a:Context):RArray Ck->Prop
  | .leaf ef => abL a ef
  | .branch _ l r => abX a l/\abX a r

private lemma z8 (a:Context):Tt a 0 0 0:=
  ⟨[],by simp[aqn,anx],by simp[aau],by simp[aqb]⟩

private lemma p6 {a:Context} {p n r:Nat} (h:Tt a p n r):
    aoa a (asx p n r):= by
  obtain⟨b,c,d,e⟩ := h
  unfold asx aoa
  cases hb:Nat.ble n p with
  | false =>
    dsimp only;rw[if_pos rfl]
    have f:p < n:= by
      have: ¬ (n ≤ p):= fun hle => by rw[Nat.ble_eq.mpr hle] at hb;cases hb
      omega
    exact⟨b,c,by rw[d,p9];omega,e⟩
  | true =>
    dsimp only;rw[if_neg Bool.false_ne_true]
    have hle:n ≤ p:= Nat.ble_eq.mp hb
    exact⟨b,c,by rw[d,p9];omega,e⟩

private lemma p5 {a:Context} {p n r:Nat} {b:OB}
    (w:Nat) (h1:Tt a p n r) (h2:aoa a b):
    (b.neg = false->Tt a (Nat.add p (Nat.mul w b.mag)) n (Nat.add r (Nat.mul w b.rad))) ∧
    (b.neg = true->Tt a p (Nat.add n (Nat.mul w b.mag)) (Nat.add r (Nat.mul w b.rad))):= by
  obtain⟨l,m,d,s⟩ := h1
  have k: ∀ {h g j:Nat},Tt a h g j →
      Tt a (Nat.add p (Nat.mul w h)) (Nat.add n (Nat.mul w g)) (Nat.add r (Nat.mul w j)):= by
    rintro h g j ⟨c,o,e,f⟩
    refine⟨z1 l (y2 w c), ?_, ?_, ?_⟩
    · rw[z0,y9]
      have y:(0:Int) ≤ w:= Int.natCast_nonneg w
      nlinarith
    · simp only[y8,z5]
      rw[y7,y4,d,e];push_cast;ring
    · have v:= y5 l (y2 w c)
      have t:= y3 (w:Int) c
      simp only[Int.natAbs_natCast] at t
      have x:= Nat.mul_le_mul_left w f
      simp only[y8,z5];omega
  constructor
  · intro q
    unfold aoa at h2;rw[q,if_neg Bool.false_ne_true] at h2
    have:= k h2;simpa [y8,z5] using this
  · intro u
    unfold aoa at h2;rw[u,if_pos rfl] at h2
    have:= k h2;simpa [y8,z5] using this

private lemma y6 {c:Context}: ∀ {f:jE},seen c f->abL c (fH8 f)
  | .le a b,h => by
    change a.denote c ≤ b.denote c at h
    obtain⟨d,g⟩ := y1 a
    obtain⟨e,j⟩ := y1 b
    change aoa c (@N3.casesOn (fun _ => OB) (aqL a) fun l k m =>
      @N3.casesOn (fun _ => OB) (aqL b) fun o n p =>
        asx (Nat.add l n) (Nat.add k o) (Nat.add m p))
    cases h1:aqL a with | mk l k m =>
    cases h2:aqL b with | mk o n p =>
    rw[h1] at d g;rw[h2] at e j;dsimp only at d g e j ⊢
    apply p6
    refine⟨z1 (y0 a) (y2 (-1) (y0 b)), ?_, ?_, ?_⟩
    · rw[z0,y9,bcG,bcG];omega
    · rw[y7,y4,d,e];simp only[y8];push_cast;ring
    · have q:= y3 (-1) (y0 b)
      have r:= y5 (y0 a) (y2 (-1) (y0 b))
      simp only[Int.natAbs_neg,Int.natAbs_one,one_mul] at q
      simp only[y8];omega
  | .lt a b,h => by
    change a.denote c < b.denote c at h
    obtain⟨d,g⟩ := y1 a
    obtain⟨e,j⟩ := y1 b
    change aoa c (@N3.casesOn (fun _ => OB) (aqL a) fun l k m =>
      @N3.casesOn (fun _ => OB) (aqL b) fun o n p =>
        asx (Nat.succ (Nat.add l n)) (Nat.add k o) (Nat.succ (Nat.add m p)))
    cases h1:aqL a with | mk l k m =>
    cases h2:aqL b with | mk o n p =>
    rw[h1] at d g;rw[h2] at e j;dsimp only at d g e j ⊢
    apply p6
    refine⟨z1 (z1 (y0 a) [1]) (y2 (-1) (y0 b)), ?_, ?_, ?_⟩
    · rw[z0,z0,y9,bcG,bcG]
      simp only[aqn,anx,add_zero];omega
    · rw[y7,y7,y4,d,e]
      simp only[aau,mul_zero,add_zero,y8,Nat.succ_eq_add_one];push_cast;ring
    · have q:= y3 (-1) (y0 b)
      have r:= y5 (y0 a) [1]
      have s:= y5 (z1 (y0 a) [1]) (y2 (-1) (y0 b))
      simp only[Int.natAbs_neg,Int.natAbs_one,one_mul,aqb] at q r
      simp only[y8,Nat.succ_eq_add_one];omega
  | .alt _ _,h => h.imp y6 y6
  | .both _ _,h => ⟨y6 h.1,y6 h.2⟩

lemma aZc {a:Context}: ∀ {t:RArray jE},present a t->abX a (aHg t)
  | .leaf _,h => y6 h
  | .branch _ _ _,h => ⟨aZc h.1,aZc h.2⟩

private lemma z2 {a:Context}: ∀ {t:RArray Ck},abX a t → ∀ i,abL a (anp t i)
  | .leaf _,h,_ => h
  | .branch mid _ _,h,i => by
    change abL a (@Bool.casesOn (fun _ => Ck) (Nat.blt i mid) (anp _ i) (anp _ i))
    cases Nat.blt i mid
    · exact z2 h.2 i
    · exact z2 h.1 i

private lemma z3 {a:Context}: ∀ {t:RArray Ck},abX a t → ∀ i {v},
    abL a v->abX a (aaB t i v)
  | .leaf _,_,_,_,hv => hv
  | .branch mid _ _,h,i,v,hv => by
    change abX a (@Bool.casesOn (fun _ => RArray Ck) (Nat.blt i mid)
      (.branch mid _ (aaB _ i v)) (.branch mid (aaB _ i v) _))
    cases Nat.blt i mid
    · exact⟨h.1,z3 h.2 i hv⟩
    · exact⟨z3 h.1 i hv,h.2⟩

lemma aZh {a:Context}: ∀ {ef:Ck},abL a ef →
    abL a (aa9 false ef)\/abL a (aa9 true ef)
  | .atom _,h => Or.inl h
  | .alt _ _,h => h
  | .both _ _,h => Or.inl h

lemma enL {a:Context} {t:RArray Ck} (h:abX a t) (i:Nat):
    abX a (aIG false i t)\/abX a (aIG true i t):=
  (aZh (z2 h i)).imp (z3 h i) (z3 h i)

lemma bkE {a:Context} {t:RArray Ck} (i:Nat)
    (l:abX a (aIG false i t)->False)
    (r:abX a (aIG true i t)->False)
    (h:abX a t):False:=
  (enL h i).elim l r

private lemma w2 {a:Context}: ∀ {ef:Ck},abL a ef->aoa a (ap9 ef)
  | .atom _,h => h
  | .alt _ _,_ => by unfold ap9 aoa;exact z8 a
  | .both l _,h => by
    cases l with
    | atom _ => exact h.1
    | alt _ _ => unfold ap9 aoa;exact z8 a
    | both _ _ => unfold ap9 aoa;exact z8 a

private lemma z7 {b:Context} {p n r:Nat}
    (u:Tt b p n r) (v:bZT p n r = true):False:= by
  obtain⟨m,g,a,w⟩ := u
  simp only[bZT,Bool.and_eq_true,Nat.ble_eq,y8,M32] at v
  cases m with
  | nil => simp only[aau] at a;omega
  | cons c0 tail =>
    simp only[aqn] at g
    simp only[aau] at a
    simp only[aqb] at w
    have t:(B32:Int) = 4294967296:= rfl
    have f:(0:Int) < (B32:Int):= by rw[t];omega
    have h:aau (B32:Int) tail = 0:= by
      by_contra d
      have q:1 ≤ |aau (B32:Int) tail| := Int.one_le_abs d
      have s:(B32:Int) ≤ |(B32:Int) * aau (B32:Int) tail| := by
        rw[abs_mul,abs_of_pos f]
        exact le_mul_of_one_le_right (le_of_lt f) q
      have c: |c0| = (c0.natAbs:Int):= Int.abs_eq_natAbs c0
      have j:(B32:Int) * aau (B32:Int) tail = (p:Int) - n - c0:= by omega
      rw[j] at s
      have l: |(p:Int) - n - c0| ≤ |(p:Int) - n| + |c0| := abs_sub ((p:Int) - n) c0
      have e: |(p:Int) - n| = (p:Int) - n:= abs_of_nonneg (by omega)
      rw[e,c] at l
      omega
    have o:(aqb tail:Int) < (B32:Int):= by omega
    have k:= z6 (B32:Int) f tail o h b 0
    rw[h,mul_zero,add_zero] at a
    rw[k,add_zero] at g
    omega

private lemma w8 (g:RArray Ck) (c d b e h p f r:Nat)
    (cont:Nat->Nat->Nat->Bool):
    aNm g c d b (e + 1) h p f r cont =
    @Bool.casesOn (fun _ => Bool) (Nat.blt h b)
      (let j:= Nat.land (Nat.shiftRight d (Nat.mul (Nat.sub h b) 21)) 2097151
       let k:= Nat.land j 511
       let v:= Nat.land (Nat.shiftRight j 9) 63
       let s:= Nat.land (Nat.shiftRight j 15) 1
       let l:= Nat.shiftRight j 16
       @OB.casesOn (fun _ => Bool) (ap9 (anp g k)) fun o m q =>
         let a:= epD p f v s l o m
         @Bool.casesOn (fun _ => Bool) o
           (h0 (Nat.add p (Nat.mul a m)) f (Nat.add r (Nat.mul a q)) cont)
           (h0 p (Nat.add f (Nat.mul a m)) (Nat.add r (Nat.mul a q)) cont))
      (let n:= Nat.land (Nat.shiftRight c (Nat.mul h 24)) 16777215
       aNm g c d b e (Nat.land n 4095) p f r fun u t w =>
       aNm g c d b e (Nat.shiftRight n 12) u t w cont):= rfl

private lemma j1 {f:Context} {g:RArray Ck} (l:abX f g)
    (j d a:Nat) (c:Nat):
    ∀ h p e r cont,
    Tt f p e r →
    (∀ p' n' r',Tt f p' n' r' → cont p' n' r' = false) →
    aNm g j d a c h p e r cont = false:= by
  induction c with
  | zero => intro _ _ _ _ _ _ _;rfl
  | succ c ih =>
    intro h p e r cont q b
    rw[w8]
    cases Nat.blt h a <;> dsimp only
    · set n:= Nat.land (Nat.shiftRight d (Nat.mul (Nat.sub h a) 21)) 2097151
      set k:= Nat.land n 511
      have m:aoa f (ap9 (anp g k)):= w2 (z2 l k)
      cases hpr:ap9 (anp g k) with
      | mk vn vm vr =>
        rw[hpr] at m;dsimp only
        have s:= p5 (epD p e (Nat.land (Nat.shiftRight n 9) 63) (Nat.land (Nat.shiftRight n 15) 1) (Nat.shiftRight n 16) vn vm) q m
        cases vn <;> dsimp only <;> rw[j5]
        · exact b _ _ _ (s.1 rfl)
        · exact b _ _ _ (s.2 rfl)
    · exact ih _ p e r _ q fun u t v o => ih _ u t v cont o b

private lemma w6 (h:RArray Ck) (d e a:Nat) (b:Nat):
    ∀ g p f r cont,
    (∀ p' n' r',cont p' n' r' = false) →
    aNm h d e a b g p f r cont = false:= by
  induction b with
  | zero => intro _ _ _ _ _ _;rfl
  | succ b ih =>
    intro g p f r cont c
    rw[w8]
    cases Nat.blt g a <;> dsimp only
    · cases ap9 (anp h _) with
      | mk vn vm vr =>
        dsimp only;cases vn <;> dsimp only <;> rw[j5] <;> exact c _ _ _
    · exact ih _ p f r _ fun k j l => ih _ k j l cont c

private lemma w3 (u:Nat) (k:Nat->Nat->Bool)
    (h: ∀ s u',k s u' = false):a9b u k = false:= by
  unfold a9b
  cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private lemma p7 (u:Nat) (k:Nat->Nat->Bool)
    (h: ∀ w u',k w u' = false):bi6 u k = false:= by
  unfold bi6
  cases Nat.beq (Nat.land u 1) 0 <;> dsimp only
  · cases Nat.beq (Nat.land u 2) 0 <;> exact h _ _
  · exact h _ _

private lemma w9 (d:RArray Ck) (b c a g p e r u:Nat)
    (cont:Nat->Bool):
    a5J d b c a (g + 1) p e r u cont =
    a9b u (fun f l =>
      aNm d b c a 32 f p e r fun j h k =>
      a5J d b c a g j h k l cont):= rfl

private lemma j2 {e:Context} {f:RArray Ck} (g:abX e f)
    (c d b:Nat) (k:Nat):
    ∀ p a r u cont,Tt e p a r →
    a5J f c d b k p a r u cont = false:= by
  induction k with
  | zero =>
    intro p a r u cont h
    change (bZT p a r && cont u) = false
    cases ho:bZT p a r
    · rfl
    · exact False.elim (z7 h ho)
  | succ k ih =>
    intro p a r u cont h
    rw[w9]
    apply w3;intro l q
    exact j1 g c d b 32 l p a r _ h fun n m o j => ih n m o q cont j

private lemma w7 (e:RArray Ck) (c d a:Nat) (g:Nat):
    ∀ p b r u cont,(∀ j,cont j = false) →
    a5J e c d a g p b r u cont = false:= by
  induction g with
  | zero =>
    intro p b r u cont f
    change (bZT p b r && cont u) = false
    rw[f];cases bZT p b r <;> rfl
  | succ g ih =>
    intro p b r u cont f
    rw[w9]
    apply w3;intro h j
    exact w6 e c d a 32 h p b r _ fun l k m => ih l k m j cont f

private lemma w4 (d:RArray Ck) (b c a g h p e r u:Nat)
    (cont:Nat->Bool):
    aGc d b c a g (h + 1) p e r u cont =
    bi6 (Nat.shiftRight u 9) (fun w l =>
      @OB.casesOn (fun _ => Bool) (ap9 (anp d (Nat.land u 511))) fun o m n =>
        @Bool.casesOn (fun _ => Bool) o
          (h0 (Nat.add p (Nat.mul w m)) e (Nat.add r (Nat.mul w n)) fun j f k =>
            aGc d b c a g h j f k l cont)
          (h0 p (Nat.add e (Nat.mul w m)) (Nat.add r (Nat.mul w n)) fun j f k =>
            aGc d b c a g h j f k l cont)):= rfl

private lemma j0 {g:Context} {f:RArray Ck} (e:abX g f)
    (b c a m:Nat) (k:Nat):
    ∀ p d r u cont,Tt g p d r →
    aGc f b c a m k p d r u cont = false:= by
  induction k with
  | zero => intro p d r u cont j;exact j2 e b c a m p d r u cont j
  | succ k ih =>
    intro p d r u cont j
    rw[w4]
    apply p7;intro w n
    have h:= w2 (z2 e (Nat.land u 511))
    cases hpr:ap9 (anp f (Nat.land u 511)) with
    | mk vn vm vr =>
      rw[hpr] at h;dsimp only
      have l:= p5 w j h
      cases vn <;> dsimp only <;> rw[j5]
      · exact ih _ _ _ _ _ (l.1 rfl)
      · exact ih _ _ _ _ _ (l.2 rfl)

private lemma w0 (e:RArray Ck) (b c a h:Nat) (g:Nat):
    ∀ p d r u cont,(∀ j,cont j = false) →
    aGc e b c a h g p d r u cont = false:= by
  induction g with
  | zero => intro p d r u cont f;exact w7 e b c a h p d r u cont f
  | succ g ih =>
    intro p d r u cont f
    rw[w4]
    apply p7;intro w j
    cases ap9 (anp e _) with
    | mk vn vm vr =>
      dsimp only
      cases vn <;> dsimp only <;> rw[j5] <;> exact ih _ _ _ _ _ f

private lemma w1 (b c a:Nat) (f:RArray Nat)
    (d:Nat) (e:RArray Ck) (u:Nat) (cont:Nat->Bool):
    aAW b c a f (d + 1) e u cont =
    (let h:= Nat.land u 3
     let j:= Nat.shiftRight u 2
     @Bool.casesOn (fun _ => Bool) (Nat.beq h 0)
       (@Bool.casesOn (fun _ => Bool) (Nat.beq h 1)
         (bOU e b c a j cont)
         (aAW b c a f d e (anp f (Nat.land j 4095)) (fun _ => cont (Nat.shiftRight j 12))))
       (let g:= Nat.land j 511
        aAW b c a f d (aIG false g e) (Nat.shiftRight j 9)
          (fun k => aAW b c a f d (aIG true g e) k cont))):= rfl

private lemma z9 (c d b:Nat) (g:RArray Nat) (a:Nat):
    ∀ e u cont,(∀ u',cont u' = false) →
    aAW c d b g a e u cont = false:= by
  induction a with
  | zero => intro _ _ _ _;rfl
  | succ a ih =>
    intro e u cont f
    rw[w1];dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · unfold bOU
        exact w0 e c d b _ _ 0 0 0 _ cont f
      · exact ih e _ _ fun _ => f _
    · exact ih _ _ _ fun _ => ih _ _ _ f

private lemma bNX {g:Context} (c d b:Nat) (h:RArray Nat) (a:Nat):
    ∀ f u cont,abX g f →
    aAW c d b h a f u cont = false:= by
  induction a with
  | zero => intro _ _ _ _;rfl
  | succ a ih =>
    intro f u cont e
    rw[w1];dsimp only
    cases Nat.beq (Nat.land u 3) 0 <;> dsimp only
    · cases Nat.beq (Nat.land u 3) 1 <;> dsimp only
      · unfold bOU
        exact j0 e c d b _ _ 0 0 0 _ cont (z8 g)
      · exact ih f _ _ e
    · cases enL e (Nat.land (Nat.shiftRight u 2) 511) with
      | inl hL => exact ih _ _ _ hL
      | inr hR => exact z9 c d b h a _ _ _ fun _ => ih _ _ _ hR

lemma itE (b d a:Nat) (f:RArray Nat)
    {c:Context} {e:RArray Ck} (u:Nat)
    (h:abX c e) (g:eoC b d a f e u = true):False:= by
  have j:eoC b d a f e u = false:=
    bNX b d a f 256 e u _ h
  rw[j] at g
  exact Bool.false_ne_true g

lemma a5l (b e a:Nat) (g:RArray Nat)
    {c:Context} {f:RArray Ck} (p:ah8)
    (h:abX c f) (j:dya b e a g p f = true):False:= by
  induction p generalizing f with
  | c u => exact itE b e a g u h j
  | d i l r ihl ihr =>
    change (dya b e a g l (aIG false i f) &&
            dya b e a g r (aIG true i f)) = true at j
    rw[Bool.and_eq_true] at j
    exact(enL h i).elim (fun k => ihl k j.1) (fun m => ihr m j.2)

def aCH (f:jE):Bool:=
  match f with
  | .alt (.le a b) (.le c d) =>
    let e:= aqL a;let g:= aqL b
    let h:= aqL c;let j:= aqL d
    bZT
      (Nat.add (Nat.add (Nat.add g.p e.n) (Nat.add j.p h.n)) 2)
      (Nat.add (Nat.add g.n e.p) (Nat.add j.n h.p))
      (Nat.add (Nat.add (Nat.add e.r g.r) (Nat.add h.r j.r)) 2)
  | _ => false

lemma aDG {e:Context} {f:jE} (g:aCH f = true):seen e f:= by
  cases f with
  | le _ _ | lt _ _ | both _ _ => cases g
  | alt f1 f2 =>
    cases f1 with
    | lt _ _ | alt _ _ | both _ _ => cases g
    | le a b =>
      cases f2 with
      | lt _ _ | alt _ _ | both _ _ => cases g
      | le c d =>
        change a.denote e ≤ b.denote e\/c.denote e ≤ d.denote e
        by_contra m
        have s:b.denote e + 1 ≤ a.denote e:= by omega
        have v:d.denote e + 1 ≤ c.denote e:= by omega
        obtain⟨h,o⟩ := y1 a
        obtain⟨j,q⟩ := y1 b
        obtain⟨k,t⟩ := y1 c
        obtain⟨l,u⟩ := y1 d
        have w:Tt e
            (Nat.add (Nat.add (Nat.add (aqL b).p (aqL a).n) (Nat.add (aqL d).p (aqL c).n)) 2)
            (Nat.add (Nat.add (aqL b).n (aqL a).p) (Nat.add (aqL d).n (aqL c).p))
            (Nat.add (Nat.add (Nat.add (aqL a).r (aqL b).r) (Nat.add (aqL c).r (aqL d).r)) 2):= by
          refine⟨z1 (z1 (z1 (y0 b) (y2 (-1) (y0 a))) (z1 (y0 d) (y2 (-1) (y0 c)))) [2], ?_, ?_, ?_⟩
          · rw[z0,z0,z0,z0,y9,y9,
                bcG,bcG,bcG,bcG]
            simp only[aqn,anx,add_zero];omega
          · rw[y7,y7,y7,y7,y4,y4,
                h,j,k,l]
            simp only[aau,mul_zero,add_zero,y8];push_cast;ring
          · have x:= y3 (-1) (y0 a)
            have y:= y3 (-1) (y0 c)
            have A:= y5 (y0 b) (y2 (-1) (y0 a))
            have B:= y5 (y0 d) (y2 (-1) (y0 c))
            have C:= y5 (z1 (y0 b) (y2 (-1) (y0 a))) (z1 (y0 d) (y2 (-1) (y0 c)))
            have z:= y5 (z1 (z1 (y0 b) (y2 (-1) (y0 a))) (z1 (y0 d) (y2 (-1) (y0 c)))) [2]
            simp only[Int.natAbs_neg,Int.natAbs_one,one_mul,aqb] at x y z
            simp only[y8];omega
        exact z7 w g

lemma auP (b d a:Nat) (e:RArray Nat)
    (c:Context) (t:RArray jE) (p:ah8)
    (h:present c t) (f:dya b d a e p (aHg t) = true):False:=
  a5l b d a e p (aZc h) f

end Sound
end

namespace L
lemma _Z0 {a b c d:ℤ}:(0≤((min (if (((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)) ((1+c)+(2*d))))+-1*((if (((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)))\/0≤ -1+-1*c+-2*d+((min (if (((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)) ((1+c)+(2*d))))):=by omega
lemma _Z1 {a b c d:ℤ}:(0≤((min (if (((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)) ((1+c)+(2*d))))+-1*((if (((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)))\/0≤ -1+-1*c+-2*d+((min (if (((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)) ((1+c)+(2*d))))):=by omega
lemma _Z2 {a:ℤ}:0≤1+-1*a+2*(((a)/2)):=by omega
lemma _Z3 {a:ℤ}:0≤(-1)*a+2*(((1+a)/2)):=by omega
lemma _Z4 {a b c:ℤ}:0≤1+((if (((a-((b+1)/2))-c)≤0) then 0 else ((a-((b+1)/2))-c)))+-2*((((if (((a-((b+1)/2))-c)≤0) then 0 else ((a-((b+1)/2))-c))+1)/2)):=by omega
lemma _Z5 {a:ℤ}:0≤2*((a+1)/2)+-1*a:=by omega
lemma _Z6 {a:ℤ}:0≤a+-2*(((a)/2)):=by omega
lemma _Z7 {a b:ℤ}:(0≤1+-1*a+-1*((min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))\/0≤1+-1*a+((if (((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)))+-1*((min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))):=by omega
lemma _Z8 {a b:ℤ}:(0≤1+-1*a+-1*((min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))\/0≤1+-1*a+((if (((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)))+-1*((min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))):=by omega
lemma _Z9 {a b c:ℤ}:(0≤ -1+-1*a+b+-1*(((c+1)/2))\/0≤(-1)*((if (((b-((c+1)/2))-a)≤0) then 0 else ((b-((c+1)/2))-a)))):=by omega
lemma c4E {a b c:ℤ}:(0≤a+-1*b+(((c+1)/2))\/0≤(-1)*a+b+-1*(((c+1)/2))+-1*((if (((b-((c+1)/2))-a)≤0) then 0 else ((b-((c+1)/2))-a)))):=by omega
lemma bTq {a b c:ℤ}:0≤1+((if ((((a-((b+1)/2))-c)-0)≤0) then 0 else (((a-((b+1)/2))-c)-0)))+-2*((((if ((((a-((b+1)/2))-c)-0)≤0) then 0 else (((a-((b+1)/2))-c)-0))+1)/2)):=by omega
lemma eUa {a b c d:ℤ}:(0≤((min (if (((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)) ((0+c)+(2*d))))+-1*((if (((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)))\/0≤(-1)*c+-2*d+((min (if (((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)) ((0+c)+(2*d))))):=by omega
lemma b6p {a b c:ℤ}:(0≤3+a+-1*((max (a+(3*1)) (max (((4*b)+(4*1))-1) ((((2*b)+a)+(2*1))-c))))\/0≤(-1)*((max (a+(3*1)) (max (((4*b)+(4*1))-1) ((((2*b)+a)+(2*1))-c))))+((max (((4*b)+(4*1))-1) ((((2*b)+a)+(2*1))-c)))):=by omega
lemma cjv {a b c:ℤ}:(0≤a+-1*((max (a+(3*0)) (max (((4*b)+(4*0))-1) ((((2*b)+a)+(2*0))-c))))\/0≤(-1)*((max (a+(3*0)) (max (((4*b)+(4*0))-1) ((((2*b)+a)+(2*0))-c))))+((max (((4*b)+(4*0))-1) ((((2*b)+a)+(2*0))-c)))):=by omega
lemma aww {a b:ℤ}:0≤a+-1*b+-2*(((a-b)/2)):=by omega
lemma aAw {a b c:ℤ}:(0≤(-1)*((max (0) (a-(((1+b)/2))-c)))\/0≤(-1)*((max (0) (a-(((1+b)/2))-c)))+a+-1*(((1+b)/2))+-1*c):=by omega
lemma bKw {a b:ℤ}:(0≤ -1+-1*a+2*b\/0≤(-1)*((if (((2*b)-a)≤0) then 0 else ((2*b)-a)))):=by omega
lemma bTr {a b c:ℤ}:(0≤ -1+-1*a+b+-1*(((c+1)/2))\/0≤(-1)*((if ((((b-((c+1)/2))-a)-0)≤0) then 0 else (((b-((c+1)/2))-a)-0)))):=by omega
lemma aAx {a b c:ℤ}:0≤1+((max (0) (a-(((1+b)/2))-c)))+-2*(((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma b6q {a:ℤ}:(0≤ -1+-1*a\/0≤(-1)*((if ((-a)≤0) then 0 else (-a)))):=by omega
lemma bTs {a b:ℤ}:(0≤a+-2*b\/0≤(-1)*a+2*b+-1*((if (((2*b)-a)≤0) then 0 else ((2*b)-a)))):=by omega
lemma bTt {a b c:ℤ}:(0≤a+-1*b+(((c+1)/2))\/0≤(-1)*a+b+-1*(((c+1)/2))+-1*((if ((((b-((c+1)/2))-a)-0)≤0) then 0 else (((b-((c+1)/2))-a)-0)))):=by omega
lemma axJ {a b:ℤ}:(0≤(-1)*((max (0) (2*a-b)))\/0≤(-1)*((max (0) (2*a-b)))+2*a+-1*b):=by omega
lemma c4F {a b:ℤ}:(0≤((min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))+-1*((((a+(3*(1-0)))+1)/2))\/0≤ -2+-1*(((b+1)/2))+((min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))):=by omega
lemma c4G {a b:ℤ}:(0≤((min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))+-1*((((a+(3*(1-1)))+1)/2))\/0≤ -1+-1*(((b+1)/2))+((min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))):=by omega
lemma b6r {a b c:ℤ}:(0≤3+4*a+-1*((max (((4*a)+(4*1))-1) ((((2*a)+b)+(2*1))-c)))\/0≤2+b+-1*c+2*a+-1*((max (((4*a)+(4*1))-1) ((((2*a)+b)+(2*1))-c)))):=by omega
lemma cjw {a b c:ℤ}:(0≤ -1+4*a+-1*((max (((4*a)+(4*0))-1) ((((2*a)+b)+(2*0))-c)))\/0≤b+-1*c+2*a+-1*((max (((4*a)+(4*0))-1) ((((2*a)+b)+(2*0))-c)))):=by omega
lemma aOa {a:ℤ}:0≤1+-1*a+2*((a/2)):=by omega
lemma bTu {a b:ℤ}:(0≤(-1)*(((a+1)/2))+((min ((a+1)/2) (b-a)))\/0≤(-1)*b+a+((min ((a+1)/2) (b-a)))):=by omega
lemma cjx {a:ℤ}:(0≤a\/0≤(-1)*((if ((-a)≤0) then 0 else (-a)))+-1*a):=by omega
lemma aX2 {a b c d:ℤ}:(0≤(-1)*((max (-a-b) (-c-d)))+-1*a+-1*b\/0≤(-1)*((max (-a-b) (-c-d)))+-1*c+-1*d):=by omega
lemma aX3 {a:ℤ}:0≤(-1)*a+2*(((a+1)/2)):=by omega
lemma aHM {a b:ℤ}:0≤a+-1*b+-8*(((a-b)/8)):=by omega
lemma eUb {a b:ℤ}:(0≤1+-1*a+-1*((min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))\/0≤1+-1*a+((if (((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)))+-1*((min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))):=by omega
lemma cDr {a b c:ℤ}:0≤1+((if ((((a-((b+1)/2))-c)-1)≤0) then 0 else (((a-((b+1)/2))-c)-1)))+-2*((((if ((((a-((b+1)/2))-c)-1)≤0) then 0 else (((a-((b+1)/2))-c)-1))+1)/2)):=by omega
lemma baP {a b:ℤ}:0≤1+-1*a+b+2*(((a-b)/2)):=by omega
lemma dRn {a b c:ℤ}:(0≤a+-1*((max (a+(3*0)) (max (((4*b)+(4*0))-0) ((((2*b)+a)+(2*0))-c))))\/0≤(-1)*((max (a+(3*0)) (max (((4*b)+(4*0))-0) ((((2*b)+a)+(2*0))-c))))+((max (((4*b)+(4*0))-0) ((((2*b)+a)+(2*0))-c)))):=by omega
lemma cDs {a b c:ℤ}:(0≤ -2+-1*a+b+-1*(((c+1)/2))\/0≤(-1)*((if ((((b-((c+1)/2))-a)-1)≤0) then 0 else (((b-((c+1)/2))-a)-1)))):=by omega
lemma aTH {a:ℤ}:0≤a+-4*(((a)/4)):=by omega
lemma a0x {a:ℤ}:0≤a+-2*((a/2)):=by omega
lemma c4H {a b c:ℤ}:(0≤1+a+-1*b+(((c+1)/2))\/0≤ -1+-1*a+b+-1*(((c+1)/2))+-1*((if ((((b-((c+1)/2))-a)-1)≤0) then 0 else (((b-((c+1)/2))-a)-1)))):=by omega
lemma bKx {a b:ℤ}:0≤(-1)*a+b+4*((a-b)/4)+3:=by omega
lemma dRo {a b c:ℤ}:(0≤4*a+-1*((max (((4*a)+(4*0))-0) ((((2*a)+b)+(2*0))-c)))\/0≤b+-1*c+2*a+-1*((max (((4*a)+(4*0))-0) ((((2*a)+b)+(2*0))-c)))):=by omega
lemma bjv {a b:ℤ}:(0≤((min ((((1+a)/2))) (b-a)))+-1*(((1+a)/2))\/0≤((min ((((1+a)/2))) (b-a)))+-1*b+a):=by omega
lemma kfW {a b:ℤ}:(0≤ -2+a+((min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))\/0≤(-1)*((if (((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)))):=by omega
lemma eUc {a b:ℤ}:(0≤((min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))+-1*((((a+(3*(0-0)))+1)/2))\/0≤(-1)*(((b+1)/2))+((min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))):=by omega
lemma b6s {a:ℤ}:0≤(-1)*a+2*((a+3*((1:ℤ)-(1:ℤ))+1)/2):=by omega
lemma cjy {a:ℤ}:0≤(-1)*a+-3+2*((a+3*((1:ℤ)-(0:ℤ))+1)/2):=by omega
lemma eUd {a b c d:ℤ}:(0≤(-1)*a+-1*b+-1*((max ((-a)-b) ((-c)-d)))\/0≤(-1)*c+-1*d+-1*((max ((-a)-b) ((-c)-d)))):=by omega
lemma a6O {a b:ℤ}:0≤3+-1*a+b+4*(((a-b)/4)):=by omega
lemma baQ {a b:ℤ}:0≤a+-1*b+-4*(((a-b)/4)):=by omega
lemma bfl {a b c:ℤ}:(0≤ -1+-1*((max (4*a+4*0-1) (2*a+b+2*0-c)))+4*a\/0≤(-1)*((max (4*a+4*0-1) (2*a+b+2*0-c)))+2*a+b+-1*c):=by omega
lemma bKy {a b c:ℤ}:(0≤3+-1*((max (4*a+4*1-1) (2*a+b+2*1-c)))+4*a\/0≤2+-1*((max (4*a+4*1-1) (2*a+b+2*1-c)))+2*a+b+-1*c):=by omega
lemma bKz {a b:ℤ}:0≤1+-1*a+-1*b+2*(((a+b)/2)):=by omega
lemma c4I {a:ℤ}:0≤2*(a/2)+-1*a+1:=by omega
lemma bfm {a b c:ℤ}:(0≤(-1)*((max (a+3*0) (((max (4*b+4*0-1) (2*b+a+2*0-c))))))+a\/0≤(-1)*((max (a+3*0) (((max (4*b+4*0-1) (2*b+a+2*0-c))))))+((max (4*b+4*0-1) (2*b+a+2*0-c)))):=by omega
lemma bK0 {a b c:ℤ}:(0≤(-1)*((max (0) (a-(((1+b)/2))-c-1+0)))\/0≤ -1+-1*((max (0) (a-(((1+b)/2))-c-1+0)))+a+-1*(((1+b)/2))+-1*c):=by omega
lemma bK1 {a b c:ℤ}:(0≤3+-1*((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-c))))))+a\/0≤(-1)*((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-c))))))+((max (4*b+4*1-1) (2*b+a+2*1-c)))):=by omega
lemma c4J {a:ℤ}:0≤ -3+-1*a+2*((((a+(3*(1-0)))+1)/2)):=by omega
lemma gLR {a b c:ℤ}:0≤1+((if (((((a-((b+1)/2))-c)-1)+0)≤0) then 0 else ((((a-((b+1)/2))-c)-1)+0)))+-2*((((if (((((a-((b+1)/2))-c)-1)+0)≤0) then 0 else ((((a-((b+1)/2))-c)-1)+0))+1)/2)):=by omega
lemma c4K {a:ℤ}:0≤(-1)*a+2*((((a+(3*(1-1)))+1)/2)):=by omega
lemma bTv {a b:ℤ}:0≤a+-1*b+-16*(((a-b)/16)):=by omega
lemma kfX {a b c:ℤ}:0≤(-1)*((if ((((a-((b+1)/2))-c)-0)≤0) then 0 else (((a-((b+1)/2))-c)-0)))+2*((((if ((((a-((b+1)/2))-c)-0)≤0) then 0 else (((a-((b+1)/2))-c)-0))+1)/2)):=by omega
lemma bK2 {a b c:ℤ}:0≤1+((max (0) (a-(((1+b)/2))-c-1+0)))+-2*(((1+((max (0) (a-(((1+b)/2))-c-1+0))))/2)):=by omega
lemma kfY {a:ℤ}:(0≤a\/0≤((if ((-a)≤0) then 0 else (-a)))+a):=by omega
lemma cDt {a:ℤ}:0≤(-1)*a+4*((a)/4)+3:=by omega
lemma bCG {a b:ℤ}:0≤a+b+-2*(((a+b)/2)):=by omega
lemma dRp {a:ℤ}:0≤(-1)*a+-3+2*((a+3*(1-0)+1)/2):=by omega
lemma bK3 {a b:ℤ}:0≤15+-1*a+b+16*(((a-b)/16)):=by omega
lemma b6t {a b c:ℤ}:0≤((max (0) (a-(((1+b)/2))-c))):=by omega
lemma c4L {a:ℤ}:0≤1+-1*(((a)/2))+2*((((((a)/2)))/2)):=by omega
lemma dRq {a:ℤ}:0≤(-1)*a+2*((a+3*((0:ℤ)-(0:ℤ))+1)/2):=by omega
lemma gLS {a b c:ℤ}:(0≤ -2+-1*a+b+-1*(((c+1)/2))\/0≤(-1)*((if (((((b-((c+1)/2))-a)-1)+0)≤0) then 0 else ((((b-((c+1)/2))-a)-1)+0)))):=by omega
lemma b6u {a b c:ℤ}:0≤((max (0) (a-(((1+b)/2))-c)))+-1*a+(((1+b)/2))+c:=by omega
lemma c4M {b c a:ℤ}:0≤ -2+-1*b+c+-2*a+((max (((4*a)+(4*1))-1) ((((2*a)+b)+(2*1))-c))):=by omega
lemma b6v {a:ℤ}:0≤1+a+-2*(((1+a)/2)):=by omega
lemma bTw {a:ℤ}:0≤a+-2*(a/2):=by omega
lemma bTx {a b c:ℤ}:(0≤(-1)*((max (0) (a-(((1+b)/2))-c-0)))\/0≤(-1)*((max (0) (a-(((1+b)/2))-c-0)))+a+-1*(((1+b)/2))+-1*c):=by omega
lemma c4N {a:ℤ}:0≤(((a)/2))+-2*((((((a)/2)))/2)):=by omega
lemma cDu {a b:ℤ}:0≤a+b+-2*(((b+a)/2)):=by omega
lemma kfZ {a:ℤ}:0≤(-1)*a+2*(((a)/2))+1:=by omega
lemma dRr {a b:ℤ}:0≤1+-1*(((a-b)/2))+2*((((((a-b)/2)))/2)):=by omega
lemma dRs {a:ℤ}:0≤(-1)*a+2*((a+3*(1-1)+1)/2):=by omega
lemma eUe {a b:ℤ}:(0≤(-1)*a+((min a b))\/0≤(-1)*b+((min a b))):=by omega
lemma bTy {a b c:ℤ}:0≤1+((max (0) (a-(((1+b)/2))-c-0)))+-2*(((1+((max (0) (a-(((1+b)/2))-c-0))))/2)):=by omega
lemma cjz {a:ℤ}:0≤1+-1*(((a)/4))+2*((((((a)/4)))/2)):=by omega
lemma bK4 {a:ℤ}:0≤3+-1*a+4*(((a)/4)):=by omega
lemma eUf {a:ℤ}:0≤(-1)*a+2*((((a+(3*(0-0)))+1)/2)):=by omega
lemma cjA {a b c:ℤ}:(0≤(-1)*((max (4*a+4*0-0) (2*a+b+2*0-c)))+4*a\/0≤(-1)*((max (4*a+4*0-0) (2*a+b+2*0-c)))+2*a+b+-1*c):=by omega
lemma kf0 {a b c d:ℤ}:(0≤(-4)*a+b+-1*((max (b-(4*a)) ((-c)-(4*d))))\/0≤(-1)*c+-4*d+-1*((max (b-(4*a)) ((-c)-(4*d))))):=by omega
lemma kf1 {a b c:ℤ}:(0≤ -1+-1*a+b+-1*(((c+1)/2))\/0≤((if ((((b-((c+1)/2))-a)-0)≤0) then 0 else (((b-((c+1)/2))-a)-0)))):=by omega
lemma b6w {a b:ℤ}:0≤7+-1*a+b+8*(((a-b)/8)):=by omega
lemma b6x {a:ℤ}:(0≤ -1+a\/0≤(-1)*((if 0<a then 1 else 0))):=by omega
lemma cDv {a b c:ℤ}:0≤(-1)*((max (0) (a-(((1+b)/2))-c)))+2*(((1+((max (0) (a-(((1+b)/2))-c))))/2)):=by omega
lemma dRt {a b:ℤ}:0≤(-1)*((min ((((1+a)/2))) (b-a)))+b+-1*a:=by omega
lemma cjB {a b c:ℤ}:(0≤(-1)*((max (a+3*0) (((max (4*b+4*0-0) (2*b+a+2*0-c))))))+a\/0≤(-1)*((max (a+3*0) (((max (4*b+4*0-0) (2*b+a+2*0-c))))))+((max (4*b+4*0-0) (2*b+a+2*0-c)))):=by omega
lemma gLT {a:ℤ}:0≤(-1)*a+2*((a+3*(0-0)+1)/2):=by omega
lemma cgJ {a:ℤ}:(0≤(-1)*a\/0≤ -1+((if 0<a then 1 else 0))):=by omega
lemma eJY {b c a:ℤ}:0≤(-1)*b+c+-2*a+((max (((4*a)+(4*0))-1) ((((2*a)+b)+(2*0))-c))):=by omega
lemma dKQ {a b c:ℤ}:(0≤(-1)*((max (0) (a-(((1+b)/2))-c-0+0)))\/0≤(-1)*((max (0) (a-(((1+b)/2))-c-0+0)))+a+-1*(((1+b)/2))+-1*c):=by omega
lemma dKR {a b c:ℤ}:(0≤(-1)*((max (0) (a-(((1+b)/2))-c-1+1)))\/0≤(-1)*((max (0) (a-(((1+b)/2))-c-1+1)))+a+-1*(((1+b)/2))+-1*c):=by omega
lemma jiW {a b c:ℤ}:(0≤1+a+-1*b+(((c+1)/2))\/0≤ -1+-1*a+b+-1*(((c+1)/2))+-1*((if (((((b-((c+1)/2))-a)-1)+0)≤0) then 0 else ((((b-((c+1)/2))-a)-1)+0)))):=by omega
lemma cgK {a b:ℤ}:(0≤((min (a) (b)))+-1*a\/0≤((min (a) (b)))+-1*b):=by omega
lemma eJZ {a b c d:ℤ}:0≤((max (-(min (a+b) (c+d))) 0))+((min (a+b) (c+d))):=by omega
lemma dKS {a b:ℤ}:0≤a+-1*b+-64*(((a-b)/64)):=by omega
lemma dKT {a b c:ℤ}:0≤1+((max (0) (a-(((1+b)/2))-c-0+0)))+-2*(((1+((max (0) (a-(((1+b)/2))-c-0+0))))/2)):=by omega
lemma dKU {a b c:ℤ}:0≤1+((max (0) (a-(((1+b)/2))-c-1+1)))+-2*(((1+((max (0) (a-(((1+b)/2))-c-1+1))))/2)):=by omega
lemma gkM {a b:ℤ}:0≤((max (0) (2*a-b))):=by omega
lemma dKV {a b:ℤ}:0≤(((a-b)/2))+-2*((((((a-b)/2)))/2)):=by omega
lemma cYE {a:ℤ}:0≤a+-8*(((a)/8)):=by omega
lemma dKW {a b:ℤ}:0≤(-1)*((min ((((1+a)/2))) (b-a)))+(((1+a)/2)):=by omega
lemma eJ0 {a b c d:ℤ}:(0≤(-1)*((max (a-4*b) (-c-4*d)))+a+-4*b\/0≤(-1)*((max (a-4*b) (-c-4*d)))+-1*c+-4*d):=by omega
lemma _L0 {a b c:ℤ} (h:(a=(b+(2*c)))):0≤(-1)*a+b+2*c:=by omega
lemma _L1 {a b c d:ℤ} (h:((a+b)=((2*c)+d))):0≤(-1)*a+-1*b+2*c+d:=by omega
lemma _L2 {a:ℤ} (h:(a≤1)):0≤1+-1*a:=by omega
lemma _L3 {a b c d:ℤ} (h:((2*a)=(((b+(4*(0:ℤ)))-(2*c))-(4*d)))):0≤2*a+-1*b+2*c+4*d:=by omega
lemma _L4 {a b:ℤ} (h:a=0\/b=0):(0≤(-1)*a\/0≤(-1)*b):=by omega
lemma _L5 {a b c d:ℤ} (h:((2*a)=(((b+(4*(0:ℤ)))-(2*c))-(4*d)))):0≤(-2)*a+b+-2*c+-4*d:=by omega
lemma _L6 {a b c:ℤ} (h:(a=((2*b)+c))):0≤a+-2*b+-1*c:=by omega
lemma _L7 {a b c d e f:ℤ} (h:(a=((((b+c)+d)-e)-f))):0≤a+-1*b+-1*c+-1*d+e+f:=by omega
lemma _L8 {a b c:ℤ} (h:(a=(b+(2*c)))):0≤a+-1*b+-2*c:=by omega
lemma _L9 {a b:ℤ} (h:(a≤(2*b))):0≤(-1)*a+2*b:=by omega
lemma atF {a b:ℤ} (h:(((-a)-1)≤(4*b))):0≤1+a+4*b:=by omega
lemma amM {a b:ℤ} (h:(a=b)):0≤a+-1*b:=by omega
lemma bTm {d e a f b c g:ℤ} (h:(((((d+e)-a)-f)-(((if (((b-((c+1)/2))-a)≤0) then 0 else ((b-((c+1)/2))-a))+1)/2))≤g)):0≤a+-1*d+-1*e+g+f+((((if (((b-((c+1)/2))-a)≤0) then 0 else ((b-((c+1)/2))-a))+1)/2)):=by omega
lemma aKj {a b c d:ℤ} (h:(1:ℤ)=1->a=(if 0<b then 1 else 0)/\c=(if 0<d then 1 else 0)):(0≤b+-1\/0≤(-1)*a):=by omega
lemma aAv {b c a d e f g:ℤ} (h:(((((b+c)-a)-d)-(((max 0 ((e-((f+1)/2))-a))+1)/2))≤g)):0≤(-1)*b+-1*c+a+d+(((1+((max (0) (e-(((1+f)/2))-a))))/2))+g:=by omega
lemma bTn {a b d e f c:ℤ} (h:a-(0:ℤ)-b-(max 0 (d-(e+1)/2-f-(0:ℤ))+1)/2≤c):(0≤2*c+-2*a+1+2*b\/0≤2*c+-2*a+1+2*b+d+-1*((e+1)/2)+-1*f):=by omega
lemma aof {a b:ℤ} (h:(a=b)):0≤(-1)*a+b:=by omega
lemma b6l {a b f c d e:ℤ} (h:0<a->min (max 0 (b+min ((b+3*((1:ℤ)-(1:ℤ))+1)/2) ((a+1)/2+(1:ℤ)-(1:ℤ)+(1:ℤ))-1)) ((1:ℤ)+f+2*c)≤2*(d+2*e)+2*c+b+(1:ℤ)-(1:ℤ)-a):(0≤(-1)*a\/0≤2*d+4*e+b+-1+-1*a+-1*f\/0≤2*d+4*e+2*c+1+-1*a+-1*((b+3*((1:ℤ)-(1:ℤ))+1)/2)\/0≤2*d+4*e+2*c+-1*a+-1*((a+1)/2)):=by omega
lemma aBh {a b c:ℤ} (h:(a=(b+(2*c)))):0≤b+-1*a+2*c:=by omega
lemma aox {a:ℤ} (h:(a≥(-(0:ℤ)))):0≤a:=by omega
lemma ark {a b c:ℤ} (h:(a=((2*b)+c))):0≤(-1)*a+2*b+c:=by omega
lemma cjq {a b f c d e:ℤ} (h:0<a->min (max 0 (b+min ((b+3*((1:ℤ)-(0:ℤ))+1)/2) ((a+1)/2+(1:ℤ)-(0:ℤ)+(1:ℤ))-1)) ((1:ℤ)+f+2*c)≤2*(d+2*e)+2*c+b+(1:ℤ)-(0:ℤ)-a):(0≤(-1)*a\/0≤2*d+4*e+b+-1*a+-1*f\/0≤2*d+4*e+2*c+2+-1*a+-1*((b+3*((1:ℤ)-(0:ℤ))+1)/2)\/0≤2*d+4*e+2*c+-1*a+-1*((a+1)/2)):=by omega
lemma aXV {a b c d e f:ℤ} (h:2*a=b+2*c-d-2*e-4*f):0≤2*a+-1*b+-2*c+d+2*e+4*f:=by omega
lemma av4 {a b:ℤ} (h:(((2*((a+1)/2))-(2*(0:ℤ)))≤b)):0≤(-2)*(((1+a)/2))+b:=by omega
lemma aHK {a b c d e f:ℤ} (h:(a=((((b+(2*c))+d)-e)-(2*f)))):0≤(-1)*a+b+2*c+d+-1*e+-2*f:=by omega
lemma c4z {b a d c e f:ℤ} (h:((b>0)->((min (if (((a+(min (((a+(3*((1:ℤ)-(0:ℤ))))+1)/2) (((((b+1)/2)+(1:ℤ))-(0:ℤ))+(1:ℤ))))-1)≤0) then 0 else ((a+(min (((a+(3*((1:ℤ)-(0:ℤ))))+1)/2) (((((b+1)/2)+(1:ℤ))-(0:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+d)+(2*c)))≤((((((2*(e+(2*f)))+(2*c))+a)+(1:ℤ))-(0:ℤ))-b)))):(0≤(-1)*b\/0≤1+a+-1*b+2*e+4*f+2*c+-1*((min (if (((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-0)))+1)/2) (((((b+1)/2)+1)-0)+1)))-1)) ((1+d)+(2*c))))):=by omega
lemma c4A {b a d c e f:ℤ} (h:((b>0)->((min (if (((a+(min (((a+(3*((1:ℤ)-(1:ℤ))))+1)/2) (((((b+1)/2)+(1:ℤ))-(1:ℤ))+(1:ℤ))))-1)≤0) then 0 else ((a+(min (((a+(3*((1:ℤ)-(1:ℤ))))+1)/2) (((((b+1)/2)+(1:ℤ))-(1:ℤ))+(1:ℤ))))-1)) (((1:ℤ)+d)+(2*c)))≤((((((2*(e+(2*f)))+(2*c))+a)+(1:ℤ))-(1:ℤ))-b)))):(0≤(-1)*b\/0≤a+-1*b+2*e+4*f+2*c+-1*((min (if (((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)≤0) then 0 else ((a+(min (((a+(3*(1-1)))+1)/2) (((((b+1)/2)+1)-1)+1)))-1)) ((1+d)+(2*c))))):=by omega
lemma bfi {a b:ℤ} (h:a=max 0 (-b)):(0≤(-1)*a\/0≤(-1)*a+-1*b):=by omega
lemma ayA {a:ℤ} (h:0≤a+(0:ℤ)):0≤a:=by omega
lemma ayB {a b:ℤ} (h:(((a-b)%2)=0)):0≤(-1)*a+b+2*(((a-b)/2)):=by omega
lemma aBi {a b c d e f:ℤ} (h:(a=((((b+(2*c))+d)-e)-(2*f)))):0≤a+-1*b+-2*c+-1*d+e+2*f:=by omega
lemma aEj {a b c d:ℤ} (h:((a+b)=((2*c)+d))):0≤a+b+-2*c+-1*d:=by omega
lemma bfj {c d a b:ℤ} (h:(1:ℤ)=1->c=(if 0<d then 1 else 0)/\a=(if 0<b then 1 else 0)):(0≤(-1)*b\/0≤a+-1):=by omega
lemma a0v {c d a b:ℤ} (h:(1:ℤ)=1->c=(if 0<d then 1 else 0)/\a=(if 0<b then 1 else 0)):(0≤b+-1\/0≤(-1)*a):=by omega
lemma bo4 {a:ℤ} (h:a≤1):0≤(-1)*a+1:=by omega
lemma aFC {a b c d e f:ℤ} (h:((2*a)=((((b+(2*c))-d)-(2*e))-(4*f)))):0≤2*a+-1*b+-2*c+d+2*e+4*f:=by omega
lemma aN8 {a b c d e f:ℤ} (h:(a=((((b+c)+d)-e)-f))):0≤(-1)*a+b+c+d+-1*e+-1*f:=by omega
lemma aXW {a b c d:ℤ} (h:(1:ℤ)=1->a=(if 0<b then 1 else 0)/\c=(if 0<d then 1 else 0)):(0≤(-1)*b\/0≤a+-1):=by omega
lemma aI8 {a b c d e f:ℤ} (h:((2*a)=((((b+(2*c))-d)-(2*e))-(4*f)))):0≤(-2)*a+b+2*c+-1*d+-2*e+-4*f:=by omega
lemma ayC {a:ℤ} (h:(a≥(-(1:ℤ)))):0≤1+a:=by omega
lemma bTo {d e a b c f:ℤ} (h:((((d-(0:ℤ))-e)-(((if ((((a-((b+1)/2))-c)-(0:ℤ))≤0) then 0 else (((a-((b+1)/2))-c)-(0:ℤ)))+1)/2))≤f)):0≤(-1)*d+e+f+((((if ((((a-((b+1)/2))-c)-0)≤0) then 0 else (((a-((b+1)/2))-c)-0))+1)/2)):=by omega
lemma aRS {a b:ℤ} (h:a≤b):0≤b+-1*a:=by omega
lemma bo5 {a c d b:ℤ} (h:a+2*min c d≤b):(0≤b+-1*a+-2*c\/0≤b+-1*a+-2*d):=by omega
lemma b6m {b a:ℤ} (h:(b=(if ((-a)≤0) then 0 else (-a)))):0≤(-1)*b+((if ((-a)≤0) then 0 else (-a))):=by omega
lemma bKt {a b c d:ℤ} (h:a=max (b+3*(1:ℤ)) (max (4*c+4*(1:ℤ)-(1:ℤ)) (2*c+b+2*(1:ℤ)-d))):(0≤b+3+-1*a\/0≤3+4*c+-1*a\/0≤b+-1*d+2+2*c+-1*a):=by omega
lemma a0w {a b c d e f:ℤ} (h:2*a=b+2*c-d-2*e-4*f):0≤(-2)*a+b+2*c+-1*d+-2*e+-4*f:=by omega
lemma aHL {a b:ℤ} (h:(((a-b)%8)=0)):0≤(-1)*a+b+8*(((a-b)/8)):=by omega
lemma bvy {a b c:ℤ} (h:a=2*b+c):0≤(-1)*a+2*b+c:=by omega
lemma aI9 {a b:ℤ} (h:(((2*((a+1)/2))-(2*(1:ℤ)))≤b)):0≤2+-2*(((1+a)/2))+b:=by omega
lemma cDl {a b d e f c:ℤ} (h:a-(1:ℤ)-b-(max 0 (d-(e+1)/2-f-(1:ℤ))+1)/2≤c):(0≤2*c+-2*a+3+2*b\/0≤2*c+-2*a+2+2*b+d+-1*((e+1)/2)+-1*f):=by omega
lemma bo6 {a:ℤ} (h:a%2=0):0≤(-1)*a+2*((a)/2):=by omega
lemma c4B {a b c d:ℤ} (h:a=max (b+3*(0:ℤ)) (max (4*c+4*(0:ℤ)-(1:ℤ)) (2*c+b+2*(0:ℤ)-d))):(0≤b+-1*a\/0≤ -1+4*c+-1*a\/0≤b+-1*d+2*c+-1*a):=by omega
lemma dRi {a b f c d e:ℤ} (h:0<a->min (max 0 (b+min ((b+3*((1:ℤ)-(0:ℤ))+1)/2) ((a+1)/2+(1:ℤ)-(0:ℤ)+(1:ℤ))-1)) ((1:ℤ)+f+2*c)≤2*(d+2*e)+2*c+b+(1:ℤ)-(0:ℤ)-a):(0≤(-1)*a\/0≤2*d+4*e+b+-1*a+-1*f\/0≤2*d+4*e+2*c+2+-1*a+-1*((b+3*(1-0)+1)/2)\/0≤2*d+4*e+2*c+-1*a+-1*((a+1)/2)):=by omega
lemma bo7 {a:ℤ} (h:a%2=0):0≤a+-2*((a)/2):=by omega
lemma aMa {b a:ℤ} (h:(((b≥a)\/(b≥0))/\((a≥b)\/(a≥0))/\((b≤0)\/(a≤0)))):(0≤a+-1*b\/0≤a):=by omega
lemma aTF {a b c:ℤ} (h:(((a≥b)\/(a≥c))/\((b≥a)\/(b≥c))/\((c≥a)\/(c≥b)))):(0≤a+-1*b\/0≤a+-1*c):=by omega
lemma aEk {a b:ℤ} (h:(((a≥b)\/(a≥0))/\((b≥a)\/(b≥0))/\((a≤0)\/(b≤0)))):(0≤(-1)*a\/0≤(-1)*b):=by omega
lemma cjr {a b c d e:ℤ} (h:(((2*a)≥(2*(b+c)))\/((2*a)≥(2*(d+e))))):(0≤(-1)*b+-1*c+a\/0≤(-1)*d+-1*e+a):=by omega
lemma aXX {a:ℤ} (h:((a%2)=0)):0≤(-1)*a+2*(((a)/2)):=by omega
lemma a3u {a b:ℤ} (h:0≤a+b+3*(0:ℤ)):0≤a+b:=by omega
lemma aXY {a b:ℤ} (h:(a≤(2*b))):0≤2*b+-1*a:=by omega
lemma baO {a b c d e f:ℤ} (h:((2*a)=((((b+(2*c))-d)-(2*e))-(4*f)))):0≤2*e+-1*b+-2*c+d+4*f+2*a:=by omega
lemma a6M {a b:ℤ} (h:((a=0)\/(b=0))):(0≤(-1)*a\/0≤(-1)*b):=by omega
lemma aN9 {a b c:ℤ} (h:(a≤((2*b)-c))):0≤(-1)*a+2*b+-1*c:=by omega
lemma aXZ {a b d e c f g:ℤ} (h:((a>0)->((a≤(max ((-b)-d) ((-e)-c)))/\((4*a)≤(max (f-(4*b)) ((-g)-(4*c))))))):(0≤(-1)*a\/0≤(-1)*a+((max (-b-d) (-e-c)))):=by omega
lemma dRj {a b f c d e:ℤ} (h:0<a->min (max 0 (b+min ((b+3*((0:ℤ)-(0:ℤ))+1)/2) ((a+1)/2+(0:ℤ)-(0:ℤ)+(0:ℤ))-1)) ((0:ℤ)+f+2*c)≤2*(d+2*e)+2*c+b+(0:ℤ)-(0:ℤ)-a):(0≤(-1)*a\/0≤2*d+4*e+b+-1*a+-1*f\/0≤2*d+4*e+2*c+1+-1*a+-1*((b+3*((0:ℤ)-(0:ℤ))+1)/2)\/0≤2*d+4*e+2*c+-1*a+-1*((a+1)/2)+1):=by omega
lemma b6n {c a b:ℤ} (h:(c≤((if (((2*a)-b)≤0) then 0 else ((2*a)-b))+(2*(0:ℤ))))):0≤(-1)*c+((if (((2*a)-b)≤0) then 0 else ((2*a)-b))):=by omega
lemma cDm {a b:ℤ} (h:(a+b)%2=0):0≤(-1)*a+-1*b+2*((a+b)/2):=by omega
lemma c4C {b c d a e f g:ℤ} (h:0≤6*b-4*c-2*d+a+11*e-4*f-a%2+28*(0:ℤ)-6*(0:ℤ)+3*g):0≤6*b+-4*c+-2*d+2*(((a)/2))+11*e+-4*f+3*g:=by omega
lemma bo8 {a b:ℤ} (h:-a-1+(1:ℤ)≤4*b):0≤a+4*b:=by omega
lemma cjs {b a c d:ℤ} (h:(((b-a)<((a+1)/2))->((((b-a)-(0:ℤ))-c)=(2*d)))):(0≤b+-1*a+-1*(((a+1)/2))\/0≤(-1)*c+b+-1*a+-2*d):=by omega
lemma aX0 {a b:ℤ} (h:(a≤b)):0≤(-1)*a+b:=by omega
lemma aMb {a b c:ℤ} (h:(a≤((max 0 ((2*b)-c))+(2*(0:ℤ))))):0≤(-1)*a+((max (0) (2*b-c))):=by omega
lemma aTG {a:ℤ} (h:((a%4)=0)):0≤(-1)*a+4*(((a)/4)):=by omega
lemma bKu {b c d a e:ℤ} (h:((((b-c)-d)-(a%2))≤e)):0≤(-1)*b+c+d+a+-2*(((a)/2))+e:=by omega
lemma dRk {a b c d e f g j:ℤ} (h:((((((2*a)+b)-c)-(2*d))≥((((-e)-f)+(2*g))-(2*d)))\/(((((2*a)+b)-c)-(2*d))≥(2*j)))):(0≤f+e+-2*g+-1*c+2*a+b\/0≤(-1)*c+2*a+-2*d+b+-2*j):=by omega
lemma aKk {a b c d:ℤ} (h:((2*a)=(((b+(4*(1:ℤ)))-(2*c))-(4*d)))):0≤ -4+2*a+-1*b+2*c+4*d:=by omega
lemma a6N {a b c:ℤ} (h:(a=((2*b)+c))):0≤(-1)*a+c+2*b:=by omega
lemma cjt {c a b d:ℤ} (h:(c=(max (a+(3*(0:ℤ))) (max (((4*b)+(4*(0:ℤ)))-(1:ℤ)) ((((2*b)+a)+(2*(0:ℤ)))-d))))):0≤(-1)*c+((max (a+(3*0)) (max (((4*b)+(4*0))-1) ((((2*b)+a)+(2*0))-d)))):=by omega
lemma b6o {c a b d:ℤ} (h:(c=(max (a+(3*(1:ℤ))) (max (((4*b)+(4*(1:ℤ)))-(1:ℤ)) ((((2*b)+a)+(2*(1:ℤ)))-d))))):0≤(-1)*c+((max (a+(3*1)) (max (((4*b)+(4*1))-1) ((((2*b)+a)+(2*1))-d)))):=by omega
lemma bTp {a b c:ℤ} (h:a≤max 0 (2*b-c)+2*(0:ℤ)):(0≤(-1)*a\/0≤(-1)*a+2*b+-1*c):=by omega
lemma bo9 {a b c d e f:ℤ} (h:(a=((((b+(2*c))+d)-e)-(2*f)))):0≤(-1)*e+b+2*c+-2*f+d+-1*a:=by omega
lemma cDn {b a c d:ℤ} (h:b-a<(a+1)/2->b-a-(1:ℤ)-c=2*d):(0≤b+-1*a+-1*((a+1)/2)\/0≤b+-1*a+-1+-1*c+-2*d):=by omega
lemma aX1 {b c a:ℤ} (h:(((b≥c)\/(b≥a))/\((c≥b)\/(c≥a))/\((a≥b)\/(a≥c)))):(0≤a+-1*b\/0≤a+-1*c):=by omega
lemma cDo {a b:ℤ} (h:(a+b)%2=0):0≤a+b+-2*((a+b)/2):=by omega
lemma bvz {a b c d:ℤ} (h:a+b=2*c+d):0≤a+b+-2*c+-1*d:=by omega
lemma bfk {a b c:ℤ} (h:(a=(b+(2*c)))):0≤(-1)*b+a+-2*c:=by omega
lemma cju {b c d a e f g:ℤ} (h:(((((((((((6*b)-(4*c))-(2*d))+a)+(11*e))-(4*f))-(a%2))+(28*(0:ℤ)))-(6*(0:ℤ)))+(3*g))≥0)):0≤(-4)*f+6*b+-4*c+11*e+-2*d+3*g+2*((a/2)):=by omega
lemma dRl {a b c d:ℤ} (h:2*a=b+4*(0:ℤ)-2*c-4*d):0≤(-2)*a+b+-2*c+-4*d:=by omega
lemma dRm {a b f c d e:ℤ} (h:0<a->min (max 0 (b+min ((b+3*((1:ℤ)-(1:ℤ))+1)/2) ((a+1)/2+(1:ℤ)-(1:ℤ)+(1:ℤ))-1)) ((1:ℤ)+f+2*c)≤2*(d+2*e)+2*c+b+(1:ℤ)-(1:ℤ)-a):(0≤(-1)*a\/0≤2*d+4*e+b+-1+-1*a+-1*f\/0≤2*d+4*e+2*c+1+-1*a+-1*((b+3*(1-1)+1)/2)\/0≤2*d+4*e+2*c+-1*a+-1*((a+1)/2)):=by omega
lemma eT9 {b a d c e f:ℤ} (h:((b>0)->((min (if (((a+(min (((a+(3*((0:ℤ)-(0:ℤ))))+1)/2) (((((b+1)/2)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)≤0) then 0 else ((a+(min (((a+(3*((0:ℤ)-(0:ℤ))))+1)/2) (((((b+1)/2)+(0:ℤ))-(0:ℤ))+(0:ℤ))))-1)) (((0:ℤ)+d)+(2*c)))≤((((((2*(e+(2*f)))+(2*c))+a)+(0:ℤ))-(0:ℤ))-b)))):(0≤(-1)*b\/0≤a+-1*b+2*e+4*f+2*c+-1*((min (if (((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)≤0) then 0 else ((a+(min (((a+(3*(0-0)))+1)/2) (((((b+1)/2)+0)-0)+0)))-1)) ((0+d)+(2*c))))):=by omega
lemma c4D {b c d a e f:ℤ} (h:b-c-d+a-e-a%2≤f):0≤f+-1*b+c+d+e+-2*(a/2):=by omega
lemma cDp {d e a b c f:ℤ} (h:((((d-(1:ℤ))-e)-(((if ((((a-((b+1)/2))-c)-(1:ℤ))≤0) then 0 else (((a-((b+1)/2))-c)-(1:ℤ)))+1)/2))≤f)):0≤1+-1*d+e+f+((((if ((((a-((b+1)/2))-c)-1)≤0) then 0 else (((a-((b+1)/2))-c)-1))+1)/2)):=by omega
lemma bvA {b a c d:ℤ} (h:(((b-a)<((a+1)/2))->((((b-a)-(0:ℤ))-c)=(2*d)))):(0≤b+-1*a+-1*(((1+a)/2))\/0≤b+-1*a+-1*c+-2*d):=by omega
lemma bvB {a b:ℤ} (h:a%2=b):0≤a+-1*b+-2*(a/2):=by omega
lemma bKv {a b c d e f:ℤ} (h:(a=((((b+c)+d)-e)-f))):0≤e+-1*b+-1*c+f+-1*d+a:=by omega
lemma bvC {a b:ℤ} (h:(a≥((2*((b+1)/2))-(2*(0:ℤ))))):0≤a+-2*(((b+1)/2)):=by omega
lemma bCF {a b c d e f:ℤ} (h:(a=((((b+(2*c))+d)-e)-(2*f)))):0≤e+-1*b+-2*c+2*f+-1*d+a:=by omega
lemma bvD {a b c:ℤ} (h:(a=((2*b)+c))):0≤a+-1*c+-2*b:=by omega
lemma cDq {a b c d e f:ℤ} (h:(((a-b)≥(2*(c+d)))\/((a-b)≥(2*(e+f))))):(0≤(-2)*c+-2*d+-1*b+a\/0≤(-1)*b+-2*e+-2*f+a):=by omega
lemma buk {a b:ℤ} (h:0≤a+b+3*(1:ℤ)):0≤a+b+3:=by omega
lemma bul {a b:ℤ} (h:a%2=b):0≤(-1)*a+b+2*(a/2):=by omega
lemma dKB {a b c d e f:ℤ} (h:((((a-b)≥(2*(c+d)))\/((a-b)≥(2*(e+f))))/\(((2*(c+d))≥(a-b))\/((2*(c+d))≥(2*(e+f))))/\(((2*(e+f))≥(a-b))\/((2*(e+f))≥(2*(c+d)))))):(0≤a+-1*b+-2*c+-2*d\/0≤a+-1*b+-2*e+-2*f):=by omega
lemma a9Z {a b:ℤ} (h:(((a-b)%4)=0)):0≤(-1)*a+b+4*(((a-b)/4)):=by omega
lemma dKC {b c a d f g e:ℤ} (h:b+c-a-d-(max 0 (f-(g+1)/2-a)+1)/2≤e):(0≤2*e+-2*b+-2*c+2*a+2*d+1\/0≤2*e+-2*b+-2*c+a+2*d+1+f+-1*((g+1)/2)):=by omega
lemma bIF {a b c:ℤ} (h:(((a-b)-((a-b)%2))≤c)):0≤(-2)*(((a-b)/2))+c:=by omega
lemma bnU {a b c d:ℤ} (h:((a>0)->(((b+(1:ℤ))-(1:ℤ))≤(c+(2*d))))):(0≤(-1)*a\/0≤(-1)*b+c+2*d):=by omega
lemma cYd {b a c d:ℤ} (h:(1:ℤ)=1->(0:ℤ)=0->b=0->a≤c\/2*a≤d):(0≤b+-1\/0≤(-1)*b+-1\/0≤(-1)*a+c\/0≤(-2)*a+d):=by omega
lemma biP {a b:ℤ} (h:((a≥b)\/(a≥0))):(0≤a+-1*b\/0≤a):=by omega
lemma bIG {a b c:ℤ} (h:0<a->b=2*a-c):(0≤(-1)*a\/0≤(-2)*a+c+b):=by omega
lemma beo {a b:ℤ} (h:((((-a)-1)+(1:ℤ))≤(4*b))):0≤4*b+a:=by omega
lemma cYe {b a c d:ℤ} (h:(((b-a)<((a+1)/2))->((((b-a)-(1:ℤ))-c)=(2*d)))):(0≤b+-1*a+-1*(((a+1)/2))\/0≤ -1+-1*c+b+-1*a+-2*d):=by omega
lemma a90 {a b:ℤ} (h:(((a+b)+(3*(0:ℤ)))≥0)):0≤a+b:=by omega
lemma bep {a:ℤ} (h:((a+(0:ℤ))≥0)):0≤a:=by omega
lemma cgA {a b c d e f:ℤ} (h:a=b+2*c+d-e-2*f):0≤a+-1*b+-2*c+-1*d+e+2*f:=by omega
lemma bnV {a b c d:ℤ} (h:((2*a)=(((b+(4*(0:ℤ)))-(2*c))-(4*d)))):0≤(-2)*c+b+-4*d+-2*a:=by omega
lemma bIH {b c a d e f g:ℤ} (h:(((((b+c)-a)-d)-(((max 0 ((((e-((f+1)/2))-a)-(1:ℤ))+(0:ℤ)))+1)/2))≤g)):0≤(-1)*b+-1*c+a+d+(((1+((max (0) (e-(((1+f)/2))-a-1+0))))/2))+g:=by omega
lemma cYf {a d b c:ℤ} (h:min ((a+1)/2) (d-a)-(0:ℤ)≤b+2*c):(0≤(-1)*((a+1)/2)+b+2*c\/0≤(-1)*d+a+b+2*c):=by omega
lemma cYg {a b c d e f:ℤ} (h:((2*a)=((((b+(2*c))-d)-(2*e))-(4*f)))):0≤(-2)*e+b+2*c+-1*d+-4*f+-2*a:=by omega
lemma biQ {a b:ℤ} (h:(((a≥b)\/(a≥0))/\((b≥a)\/(b≥0))/\((a≤0)\/(b≤0)))):(0≤a+-1*b\/0≤a):=by omega
lemma a6n {a b:ℤ} (h:((a=0)\/(b=0))):(0≤(-1)*a\/0≤(-1)*b):=by omega
lemma biR {a:ℤ} (h:((a%2)=0)):0≤(-1)*a+2*((a/2)):=by omega
lemma aZ8 {a b c d:ℤ} (h:((2*a)=(((b+(4*(1:ℤ)))-(2*c))-(4*d)))):0≤4+-2*a+b+-2*c+-4*d:=by omega
lemma bII {a b c:ℤ} (h:4*((a-b)/4)≤c):0≤c+-4*((a-b)/4):=by omega
lemma cYh {a b c d e f:ℤ} (h:a=b+c+d-e-f):0≤(-1)*a+b+c+d+-1*e+-1*f:=by omega
lemma bBr {a b c d:ℤ} (h:((2*a)=(((b+(4*(0:ℤ)))-(2*c))-(4*d)))):0≤2*c+-1*b+4*d+2*a:=by omega
lemma bIJ {a b:ℤ} (h:((a≤0)\/(b≤0))):(0≤(-1)*a\/0≤(-1)*b):=by omega
lemma czM {c a b:ℤ} (h:(1:ℤ)=1->c=0\/0<a->a+1≤b+2*(1:ℤ)):(0≤(-1)*a\/0≤(-1)*a+b+1):=by omega
lemma ber {c a b d:ℤ} (h:(c=(max (a+(3*(0:ℤ))) (max (((4*b)+(4*(0:ℤ)))-(1:ℤ)) ((((2*b)+a)+(2*(0:ℤ)))-d))))):0≤(-1)*c+((max (a+3*0) (((max (4*b+4*0-1) (2*b+a+2*0-d)))))):=by omega
lemma czN {a b c:ℤ} (h:((a≥b)\/(a≥c))):(0≤a+-1*b\/0≤(-1)*c+a):=by omega
lemma gkE {a b c d:ℤ} (h:a=max (b+3*(0:ℤ)) (max (4*c+4*(0:ℤ)-(0:ℤ)) (2*c+b+2*(0:ℤ)-d))):(0≤b+-1*a\/0≤4*c+-1*a\/0≤b+-1*d+2*c+-1*a):=by omega
lemma cgB {a b c d e f:ℤ} (h:a=b+c+d-e-f):0≤a+-1*b+-1*c+-1*d+e+f:=by omega
lemma bnW {a b:ℤ} (h:((((-a)-1)+(1:ℤ))≤(4*b))):0≤a+4*b:=by omega
lemma gkF {a b f c d e:ℤ} (h:0<a->min (max 0 (b+min ((b+3*((0:ℤ)-(0:ℤ))+1)/2) ((a+1)/2+(0:ℤ)-(0:ℤ)+(0:ℤ))-1)) ((0:ℤ)+f+2*c)≤2*(d+2*e)+2*c+b+(0:ℤ)-(0:ℤ)-a):(0≤(-1)*a\/0≤2*d+4*e+b+-1*a+-1*f\/0≤2*d+4*e+2*c+1+-1*a+-1*((b+3*(0-0)+1)/2)\/0≤2*d+4*e+2*c+-1*a+-1*((a+1)/2)+1):=by omega
lemma bBs {a b c d e f:ℤ} (h:(a=((((b+c)+d)-e)-f))):0≤(-1)*e+b+c+-1*f+d+-1*a:=by omega
lemma bIK {c a b d:ℤ} (h:(c=(max (a+(3*(1:ℤ))) (max (((4*b)+(4*(1:ℤ)))-(1:ℤ)) ((((2*b)+a)+(2*(1:ℤ)))-d))))):0≤(-1)*c+((max (a+3*1) (((max (4*b+4*1-1) (2*b+a+2*1-d)))))):=by omega
lemma bBt {a b:ℤ} (h:(((a+b)+(3*(0:ℤ)))≥0)):0≤b+a:=by omega
lemma gkG {b c a d f g e:ℤ} (h:b+c-a-d-(max 0 (f-(g+1)/2-a-(1:ℤ)+(0:ℤ))+1)/2≤e):(0≤2*e+-2*b+-2*c+2*a+2*d+1\/0≤2*e+-2*b+-2*c+a+2*d+f+-1*((g+1)/2)):=by omega
lemma czO {a b c:ℤ} (h:((a≥b)\/(a≥c))):(0≤a+-1*b\/0≤a+-1*c):=by omega
lemma bIL {a b:ℤ} (h:(((a+b)%2)=0)):0≤(-1)*a+-1*b+2*(((a+b)/2)):=by omega
lemma czP {a b c:ℤ} (h:a=b+2*c):0≤a+-1*b+-2*c:=by omega
lemma eJL {b a c d:ℤ} (h:b-a<(a+1)/2->b-a-(0:ℤ)-c=2*d):(0≤b+-1*a+-1*((a+1)/2)\/0≤b+-1*a+-1*c+-2*d):=by omega
lemma dKD {c a b d:ℤ} (h:(c=(max (a+(3*(0:ℤ))) (max (((4*b)+(4*(0:ℤ)))-(0:ℤ)) ((((2*b)+a)+(2*(0:ℤ)))-d))))):0≤(-1)*c+((max (a+(3*0)) (max (((4*b)+(4*0))-0) ((((2*b)+a)+(2*0))-d)))):=by omega
lemma cgC {a b:ℤ} (h:(a≥((2*((b+1)/2))-(2*(1:ℤ))))):0≤2+a+-2*(((b+1)/2)):=by omega
lemma cYi {a b:ℤ} (h:(a-b)%32=0):0≤a+-1*b+-32*((a-b)/32):=by omega
lemma cYj {a b c d e f:ℤ} (h:a=b+2*c+d-e-2*f):0≤(-1)*a+b+2*c+d+-1*e+-2*f:=by omega
lemma cYk {a b d e c f g:ℤ} (h:0<a->a≤max (-(b+d)) (-(e+c))/\4*a≤max (f-4*b) (-g-4*c)):(0≤(-1)*a\/0≤(-1)*a+-1*b+-1*d\/0≤(-1)*a+-1*e+-1*c):=by omega
lemma bRD {b a c d:ℤ} (h:(((b-a)<((a+1)/2))->((((b-a)-(1:ℤ))-c)=(2*d)))):(0≤b+-1*a+-1*(((1+a)/2))\/0≤ -1+b+-1*a+-1*c+-2*d):=by omega
lemma cYl {a b c d e:ℤ} (h:a-b-c+4*(d/4)≤e):0≤e+-1*a+b+c+-4*((d)/4):=by omega
lemma cYm {a b c d:ℤ} (h:(((min ((a+1)/2) (b-a))-(1:ℤ))≤(c+(2*d)))):0≤1+c+2*d+-1*((min ((a+1)/2) (b-a))):=by omega
lemma cYn {a b:ℤ} (h:(a-b)%32=0):0≤(-1)*a+b+32*((a-b)/32):=by omega
lemma b3I {b c a d e:ℤ} (h:(((((((((15*b)-(20*c))+(3*a))+(6*d))+(2*e))-(a%2))+(50*(0:ℤ)))-(2*(0:ℤ)))≥0)):0≤15*b+-20*c+2*a+6*d+2*e+2*(((a)/2)):=by omega
lemma czQ {a b c d:ℤ} (h:2*a=b+4*(1:ℤ)-2*c-4*d):0≤2*a+-1*b+-4+2*c+4*d:=by omega
lemma dKE {a b c:ℤ} (h:(1:ℤ)=1->a=0\/0<b->b+1≤c+2*(1:ℤ)):(0≤a+-1\/0≤(-1)*a+-1\/0≤(-1)*b+c+1):=by omega
lemma bIM {a b c:ℤ} (h:(((a-b)-((a-b)%16))≤c)):0≤(-16)*(((a-b)/16))+c:=by omega
lemma bnX {a b c:ℤ} (h:(a≤((max 0 ((2*b)-c))+(2*(1:ℤ))))):0≤2+-1*a+((max (0) (2*b-c))):=by omega
lemma bRE {c d a b:ℤ} (h:(((1:ℤ)=1)->(((c≤0)\/(d=1))/\((c>0)\/(d=0))/\((a≤0)\/(b=1))/\((a>0)\/(b=0))))):(0≤ -1+a\/0≤(-1)*b):=by omega
lemma cYo {a b c:ℤ} (h:((-((a+b)%2))≤c)):0≤a+b+-2*(((a+b)/2))+c:=by omega
lemma cgD {a b c d:ℤ} (h:((a>0)->(((b+(0:ℤ))-(0:ℤ))≤(c+(2*d))))):(0≤(-1)*a\/0≤(-1)*b+c+2*d):=by omega
lemma cYp {a b c d:ℤ} (h:2*a=b+4*(0:ℤ)-2*c-4*d):0≤2*a+-1*b+2*c+4*d:=by omega
lemma jiT {b a:ℤ} (h:(b=(if ((-a)≤0) then 0 else (-a)))):0≤b+-1*((if ((-a)≤0) then 0 else (-a))):=by omega
lemma cgE {a b:ℤ} (h:((a%2)=b)):0≤(-1)*a+2*(((a)/2))+b:=by omega
lemma eJM {a b c d e:ℤ} (h:a+4*(0:ℤ)≥b-c\/a+4*(0:ℤ)≥2*d+4*e):(0≤a+-1*b+c\/0≤a+-2*d+-4*e):=by omega
lemma cYq {a b:ℤ} (h:(((a-b)%16)=0)):0≤(-1)*a+b+16*(((a-b)/16)):=by omega
lemma bIN {a b c:ℤ} (h:a≤2*b-c):0≤2*b+-1*a+-1*c:=by omega
lemma b3J {b c a d e:ℤ} (h:(((((((((9*b)-(12*c))+(2*a))-(12*d))+(8*e))-(12*(a%2)))+(40*(0:ℤ)))+(144*(0:ℤ)))≥0)):0≤9*b+-12*c+-10*a+-12*d+8*e+24*(((a)/2)):=by omega
lemma czR {a b:ℤ} (h:((a%2)=b)):0≤a+-2*(((a)/2))+-1*b:=by omega
lemma czS {a b:ℤ} (h:(((a+b)%2)=0)):0≤(-1)*b+-1*a+2*(((a+b)/2)):=by omega
lemma b3K {a b c:ℤ} (h:a=2*b+c):0≤a+-2*b+-1*c:=by omega
lemma eJN {a b d e c f g:ℤ} (h:((a>0)->((a≤(max ((-b)-d) ((-e)-c)))/\((4*a)≤(max (f-(4*b)) ((-g)-(4*c))))))):(0≤(-1)*a\/0≤(-1)*a+((max ((-b)-d) ((-e)-c)))):=by omega
lemma czT {a b f g c d e:ℤ} (h:0<a->a≤max (-(b+f)) (-(g+c))/\4*a≤max (d-4*b) (-e-4*c)):(0≤(-1)*a\/0≤(-4)*a+d+-4*b\/0≤(-4)*a+-1*e+-4*c):=by omega
lemma dKF {a b c d:ℤ} (h:a+b=2*c+d):0≤(-1)*a+-1*b+2*c+d:=by omega
lemma bRF {a b c:ℤ} (h:((4*((a-b)/4))≤c)):0≤(-4)*(((a-b)/4))+c:=by omega
lemma czU {b c d a e f g:ℤ} (h:((((((((((((17*b)-(3*c))-(16*d))+(5*a))+(10*e))-(5*f))-(6*(a%2)))+(59*(0:ℤ)))-(16*(0:ℤ)))+(2*g))+(7*(0:ℤ)))≥0)):0≤17*b+-3*c+-16*d+-1*a+10*e+-5*f+12*(((a)/2))+2*g:=by omega
lemma bIO {a b c:ℤ} (h:((((a-b)+c)+2)≥0)):0≤2+-1*b+a+c:=by omega
lemma eJO {c a b:ℤ} (h:(c≤((if (((2*a)-b)≤0) then 0 else ((2*a)-b))+(2*(1:ℤ))))):0≤2+-1*c+((if (((2*a)-b)≤0) then 0 else ((2*a)-b))):=by omega
lemma b3L {a b c d:ℤ} (h:(((1:ℤ)=1)->(((a≤0)\/(b=1))/\((a>0)\/(b=0))/\((c≤0)\/(d=1))/\((c>0)\/(d=0))))):(0≤ -1+a\/0≤(-1)*b):=by omega
lemma eJP {a b c d:ℤ} (h:2*a=b+4*(1:ℤ)-2*c-4*d):0≤(-2)*a+b+4+-2*c+-4*d:=by omega
lemma cgF {a b c d:ℤ} (h:(((min ((a+1)/2) (b-a))-(0:ℤ))≤(c+(2*d)))):0≤(-1)*((min ((((1+a)/2))) (b-a)))+c+2*d:=by omega
lemma dKG {a b c d:ℤ} (h:(((min ((a+1)/2) (b-a))-(0:ℤ))≤(c+(2*d)))):0≤c+2*d+-1*((min ((a+1)/2) (b-a))):=by omega
lemma dKH {a b c d:ℤ} (h:((a>0)->(((b+(1:ℤ))-(1:ℤ))≤(c+(2*d))))):(0≤(-1)*a\/0≤c+-1*b+2*d):=by omega
lemma cYr {a b:ℤ} (h:-(a+1)≤4*b):0≤4*b+a+1:=by omega
lemma b3M {a b:ℤ} (h:(((a+b)+(3*(1:ℤ)))≥0)):0≤3+a+b:=by omega
lemma b3N {a b:ℤ} (h:(((a+b)+(3*(1:ℤ)))≥0)):0≤3+b+a:=by omega
lemma czV {a b:ℤ} (h:((a+b)≥0)):0≤b+a:=by omega
lemma cYs {c d a b:ℤ} (h:(((1:ℤ)=1)->(((c≤0)\/(d=1))/\((c>0)\/(d=0))/\((a≤0)\/(b=1))/\((a>0)\/(b=0))))):(0≤(-1)*a\/0≤ -1+b):=by omega
lemma czW {a b:ℤ} (h:a=max 0 (-b)):0≤a+b:=by omega
lemma czX {a b c d:ℤ} (h:(((min ((a+1)/2) (b-a))-(1:ℤ))≤(c+(2*d)))):0≤1+-1*((min ((((1+a)/2))) (b-a)))+c+2*d:=by omega
lemma bRG {a b c d e f:ℤ} (h:((((a-(0:ℤ))-b)-(((max 0 (((c-((d+1)/2))-e)-(0:ℤ)))+1)/2))≤f)):0≤(-1)*a+b+(((1+((max (0) (c-(((1+d)/2))-e-0))))/2))+f:=by omega
lemma eJQ {a b c:ℤ} (h:a≤max 0 (2*b-c)+2*(1:ℤ)):(0≤(-1)*a+2\/0≤(-1)*a+2*b+-1*c+2):=by omega
lemma dKI {a b c:ℤ} (h:a≤max 0 (2*b-c)+2*(1:ℤ)):(0≤(-1)*a+2\/0≤(-1)*a+2+2*b+-1*c):=by omega
lemma dKJ {a b:ℤ} (h:((a≥b)\/(a≥0))):(0≤(-1)*b+a\/0≤a):=by omega
lemma bIP {a b:ℤ} (h:((a-(a%4))≤b)):0≤(-4)*(((a)/4))+b:=by omega
lemma cYt {a b c d:ℤ} (h:((a>0)->(((b+(0:ℤ))-(1:ℤ))≤(c+(2*d))))):(0≤(-1)*a\/0≤1+-1*b+c+2*d):=by omega
lemma gkH {a d b c:ℤ} (h:min ((a+1)/2) (d-a)-(1:ℤ)≤b+2*c):(0≤(-1)*((a+1)/2)+1+b+2*c\/0≤(-1)*d+a+1+b+2*c):=by omega
lemma gkI {d e a f b c g:ℤ} (h:(((((d+e)-a)-f)-(((if (((((b-((c+1)/2))-a)-(1:ℤ))+(0:ℤ))≤0) then 0 else ((((b-((c+1)/2))-a)-(1:ℤ))+(0:ℤ)))+1)/2))≤g)):0≤a+-1*d+-1*e+g+f+((((if (((((b-((c+1)/2))-a)-1)+0)≤0) then 0 else ((((b-((c+1)/2))-a)-1)+0))+1)/2)):=by omega
lemma cYu {b c d a e f:ℤ} (h:((((((((((9*b)-c)-(10*d))+(2*a))+(4*e))-f)-(3*(a%2)))+(31*(0:ℤ)))+(3*(0:ℤ)))≥0)):0≤9*b+-1*c+-10*d+-1*a+4*e+-1*f+6*(((a)/2)):=by omega
lemma czY {a b c:ℤ} (h:((a≥b)\/(a≥c))):(0≤(-1)*b+a\/0≤(-1)*c+a):=by omega
lemma bRH {a b c d e f g j:ℤ} (h:(((((((((((7*a)-(3*b))-(6*c))-d)+(2*e))+(24*(0:ℤ)))+(3*f))-(2*g))+(2*(0:ℤ)))+(2*j))≥0)):0≤7*a+-3*b+-6*c+-1*d+2*e+3*f+-2*g+2*j:=by omega
lemma dKK {c a b:ℤ} (h:((((1:ℤ)=1)/\((c=0)\/(a>0)))->((a+1)≤(b+(2*(1:ℤ)))))):(0≤(-1)*a\/0≤1+-1*a+b):=by omega
lemma b3O {b c d a e f:ℤ} (h:(((((((((((4*b)-(2*c))-(1*d))+(2*a))-(3*e))-(5*(a%2)))+(17*(0:ℤ)))-(8*(0:ℤ)))+(1*f))+(1*(0:ℤ)))≥0)):0≤4*b+-2*c+-1*d+-3*a+-3*e+10*(((a)/2))+f:=by omega
lemma eJR {a b c d:ℤ} (h:((a>0)->(((b+(0:ℤ))-(0:ℤ))≤(c+(2*d))))):(0≤(-1)*a\/0≤c+-1*b+2*d):=by omega
lemma jiU {a b c:ℤ} (h:(1:ℤ)=1->a=1->b= -2->0≤c):(0≤(-1)*a\/0≤a+-2\/0≤b+1\/0≤(-1)*b+-3\/0≤c):=by omega
lemma eJS {a b c:ℤ} (h:((a>0)->(b=((2*a)-c)))):(0≤(-1)*a\/0≤b+-2*a+c):=by omega
lemma cYv {b c d a e:ℤ} (h:((((b-c)-d)-(a%2))≤e)):0≤(-1)*b+c+a+d+-2*((a/2))+e:=by omega
lemma dKL {a b c d:ℤ} (h:((2*a)=(((b+(4*(1:ℤ)))-(2*c))-(4*d)))):0≤ -4+2*c+-1*b+4*d+2*a:=by omega
lemma dKM {b c d a e f g:ℤ} (h:((((((((((((17*b)-(3*c))-(16*d))+(5*a))+(10*e))-(5*f))-(6*(a%2)))+(59*(1:ℤ)))-(16*(1:ℤ)))+(2*g))+(7*(0:ℤ)))≥0)):0≤43+17*b+-3*c+-16*d+-1*a+10*e+-5*f+12*(((a)/2))+2*g:=by omega
lemma eJT {a b:ℤ} (h:2*((a+1)/2)-2*(0:ℤ)≤b):0≤b+-2*((a+1)/2):=by omega
lemma eJU {a b c:ℤ} (h:a=b+2*c):0≤(-1)*a+b+2*c:=by omega
lemma b3P {a b c d e f g j:ℤ} (h:(((((((((((7*a)-(3*b))-(6*c))-d)+(2*e))+(24*(1:ℤ)))+(3*f))-(2*g))+(2*(0:ℤ)))+(2*j))≥0)):0≤24+7*a+-3*b+-6*c+-1*d+2*e+3*f+-2*g+2*j:=by omega
lemma eJV {a b c d:ℤ} (h:((a+(2*(min b c)))≤d)):0≤(-1)*a+d+-2*((min b c)):=by omega
lemma cYw {b c d a e:ℤ} (h:((((b-c)-d)-(4*((a/4)%2)))≤e)):0≤(-1)*b+c+d+4*(((a)/4))+-8*((((((a)/4)))/2))+e:=by omega
lemma cYx {a b c:ℤ} (h:((a+(2*((b-a)/4)))≤c)):0≤(-1)*a+-2*(((b-a)/4))+c:=by omega
lemma eJW {a b:ℤ} (h:((a%2)=b)):0≤a+-1*b+-2*((a/2)):=by omega
lemma gkJ {b a c:ℤ} (h:(((0:ℤ)≥(b-(4*a)))\/((0:ℤ)≥(4*(c-a))))):(0≤(-1)*b+4*a\/0≤(-1)*c+a):=by omega
lemma cgG {c a b d:ℤ} (h:(c=(max (a+(3*(0:ℤ))) (max (((4*b)+(4*(0:ℤ)))-(0:ℤ)) ((((2*b)+a)+(2*(0:ℤ)))-d))))):0≤(-1)*c+((max (a+3*0) (((max (4*b+4*0-0) (2*b+a+2*0-d)))))):=by omega
lemma cYy {b c d a e f g:ℤ} (h:((((((((((((8*b)-(1*c))-(8*d))+(3*a))+(9*e))-(4*f))-(5*(a%2)))+(31*(0:ℤ)))-(17*(0:ℤ)))+(2*g))+(24*(0:ℤ)))≥0)):0≤8*b+-1*c+-8*d+-2*a+9*e+-4*f+10*(((a)/2))+2*g:=by omega
lemma eJX {a b:ℤ} (h:((a%2)=b)):0≤(-1)*a+b+2*((a/2)):=by omega
lemma cYz {b c d a e f:ℤ} (h:(((((((((((4*b)-(2*c))-(1*d))+(2*a))-(3*e))-(5*(a%2)))+(17*(0:ℤ)))-(8*(0:ℤ)))+(1*f))+(1*(1:ℤ)))≥0)):0≤1+4*b+-2*c+-1*d+-3*a+-3*e+10*(((a)/2))+f:=by omega
lemma dKN {b c d a e f:ℤ} (h:(((((((((((4*b)-(2*c))-(1*d))+(2*a))-(3*e))-(5*(a%2)))+(17*(1:ℤ)))-(8*(1:ℤ)))+(1*f))+(1*(0:ℤ)))≥0)):0≤9+4*b+-2*c+-1*d+-3*a+-3*e+10*(((a)/2))+f:=by omega
lemma cYA {a:ℤ} (h:((a%4)=0)):0≤(-1)*a+4*((a)/4):=by omega
lemma cgH {a b:ℤ} (h:((a+b)≥0)):0≤a+b:=by omega
lemma dKO {b c a d e f g:ℤ} (h:(((((b+c)-a)-d)-(((max 0 ((((e-((f+1)/2))-a)-(1:ℤ))+(1:ℤ)))+1)/2))≤g)):0≤(-1)*b+-1*c+a+d+(((1+((max (0) (e-(((1+f)/2))-a-1+1))))/2))+g:=by omega
lemma cgI {a b c d:ℤ} (h:((a+(2*(min b c)))≤d)):0≤(-1)*a+-2*((min (b) (c)))+d:=by omega
lemma gkK {b c d a e f g:ℤ} (h:0≤6*b-4*c-2*d+a+11*e-4*f-a%2+28*(1:ℤ)-6*(0:ℤ)+3*g):0≤6*b+-4*c+-2*d+2*(((a)/2))+11*e+-4*f+28+3*g:=by omega
lemma jiV {b c d a e f g:ℤ} (h:0≤6*b-4*c-2*d+a+11*e-4*f-a%2+28*(1:ℤ)-6*(1:ℤ)+3*g):0≤6*b+-4*c+-2*d+2*(((a)/2))+11*e+-4*f+22+3*g:=by omega
lemma cYB {a b c:ℤ} (h:(((a-b)-((a-b)%2))≤c)):0≤c+-2*(((a-b)/2)):=by omega
lemma cYC {a:ℤ} (h:((a%4)=0)):0≤a+-4*((a)/4):=by omega
lemma cYD {a:ℤ} (h:((a%8)=0)):0≤(-1)*a+8*(((a)/8)):=by omega
lemma gkL {a b c d:ℤ} (h:0<a->b+(1:ℤ)-(1:ℤ)≤c+2*d):(0≤(-1)*a\/0≤(-1)*b+c+2*d):=by omega
lemma dKP {a b:ℤ} (h:(a-b)%8=0):0≤a+-1*b+-8*((a-b)/8):=by omega
end L
end ProximityPrize.SubmissionBinaryLower.CV.Eg
namespace ProximityPrize.SubmissionBinaryLower.uhf
def uev (e i b H:ℤ):Prop:=(e=0/\i=0/\b=0/\H=0)\/(e=1/\i=0/\b=0/\H=0)\/(e=1/\i=0/\b=0/\H=1)\/(e=1/\i=1/\b=0/\H=0)\/(e=1/\i=1/\b=1/\H=0)
end ProximityPrize.SubmissionBinaryLower.uhf

namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open CV
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type}:= @RArray.leaf α
private abbrev b {α:Type}:= @RArray.branch α
private abbrev q:= jE.le (.num 0)
private abbrev o:= jE.alt
private abbrev k:= Expr.num
private abbrev a:= Expr.add
private abbrev m:= Expr.mulL
private abbrev v:= Expr.var
abbrev LQ:=(v 30)
abbrev a7y:=(a (k 1) LQ)
abbrev Dj:=(v 10)
abbrev Vk:=(m (-2) Dj)
abbrev O3:=(m (-1) LQ)
abbrev aag:=(m 2 Dj)
abbrev Oe:=(v 31)
abbrev ayP:=(l (q Oe))
abbrev asn:=(m (-2) LQ)
abbrev acr:=(v 41)
abbrev Ri:=(m (-1) Oe)
abbrev aDo:=(q Ri)
abbrev am6:=(m 2 LQ)
abbrev aiC:=(m (-1) acr)
abbrev Sj:=(v 32)
abbrev Tx:=(m (-1) Sj)
abbrev DM:=(m (-1) Dj)
abbrev Rc:=(v 33)
abbrev awJ:=(l (q Rc))
abbrev SG:=(m (-1) Rc)
abbrev aGX:=(q SG)
abbrev tX:=(m (-1) (v 8))
abbrev VZ:=(v 34)
abbrev bU5:=(m (-4) LQ)
abbrev Lr:=(v 27)
abbrev abD:=(m (-1) VZ)
abbrev b8k:=(m 4 LQ)
abbrev Ni:=(m (-1) Lr)
abbrev aaZ:=(v 35)
abbrev cmx:=(q (a aaZ abD))
abbrev abW:=(m (-1) aaZ)
abbrev d1s:=(a abW VZ)
abbrev aaS:=(v 36)
abbrev ajk:=(v 44)
abbrev KU:=(v 26)
abbrev abR:=(m (-1) aaS)
abbrev aj9:=(m (-1) ajk)
abbrev Gu:=(m (-1) (v 2))
abbrev Oa:=(m (-1) KU)
abbrev IK:=(m (-1) (v 3))
abbrev Vz:=(v 37)
abbrev abd:=(v 39)
abbrev adK:=(m (-1) abd)
abbrev ag2:=(m 4 (v 3))
abbrev abE:=(m (-1) Vz)
abbrev d1t:=(m (-4) ajk)
abbrev MQ:=(m (-1) (v 0))
abbrev ahK:=(m (-4) (v 3))
abbrev Gq:=(v 11)
abbrev Xa:=(m (-2) Gq)
abbrev bwX:=(l (q (a (v 8) Xa)))
abbrev aSc:=(a (k 1) tX)
abbrev aah:=(m 2 Gq)
abbrev d1u:=(a aSc aah)
abbrev a4f:=(l (q d1u))
abbrev OH:=(v 25)
abbrev af6:=(v 43)
abbrev ajT:=(m (-1) af6)
abbrev GE:=(v 12)
abbrev aT7:=(m (-4) GE)
abbrev aQv:=(a (v 2) IK)
abbrev Ib:=(v 13)
abbrev azK:=(m (-4) Ib)
abbrev Hk:=(v 14)
abbrev a1h:=(m (-4) Hk)
abbrev dav:=(l (q (a (v 5) a1h)))
abbrev Ii:=(v 15)
abbrev aH4:=(m (-4) Ii)
abbrev d1v:=(l (q (a (v 6) aH4)))
abbrev Mb:=(v 16)
abbrev azL:=(m (-4) Mb)
abbrev KG:=(v 17)
abbrev axg:=(m (-4) KG)
abbrev fay:=(q (a (v 7) axg))
abbrev d1w:=(a Hk Mb)
abbrev LH:=(v 18)
abbrev aeA:=(m (-2) LH)
abbrev Nw:=(m (-1) Hk)
abbrev aKO:=(a (k 1) Nw)
abbrev NW:=(m (-1) Mb)
abbrev afQ:=(m 2 LH)
abbrev MB:=(v 19)
abbrev aeW:=(m (-2) MB)
abbrev d1x:=(l (q (a Ib aeW)))
abbrev MT:=(m (-1) Ib)
abbrev aH5:=(a (k 1) MT)
abbrev aeX:=(m 2 MB)
abbrev daw:=(l (q (a aH5 aeX)))
abbrev Kw:=(v 20)
abbrev agC:=(m (-2) Kw)
abbrev d1y:=(a Hk agC)
abbrev ajI:=(m 2 Kw)
abbrev d1z:=(l (q (a aKO ajI)))
abbrev La:=(v 21)
abbrev agr:=(m (-2) La)
abbrev Il:=(m (-1) GE)
abbrev bbH:=(a (k 1) Il)
abbrev alG:=(m 2 La)
abbrev Im:=(v 22)
abbrev af7:=(m (-2) Im)
abbrev ai6:=(m 2 Im)
abbrev KL:=(v 23)
abbrev af4:=(m (-2) KL)
abbrev hiS:=(a (a (a Hk Ii) GE) af4)
abbrev Nm:=(m (-1) Ii)
abbrev ahL:=(m 2 KL)
abbrev ai7:=(l (q (v 8)))
abbrev avz:=(l (q Lr))
abbrev aaW:=(v 38)
abbrev a4g:=(m (-2) aaW)
abbrev aca:=(v 42)
abbrev aes:=(m (-1) aca)
abbrev a4h:=(m 2 aaW)
abbrev acN:=(m (-1) aaW)
abbrev arS:=(m (-2) OH)
abbrev atd:=(m 2 OH)
abbrev aCg:=(l (q LQ))
abbrev aEy:=(m 2 acr)
abbrev OG:=(v 28)
abbrev Me:=(v 29)
abbrev OI:=(m (-1) Me)
abbrev bkK:=(l (q aca))
abbrev dax:=(l (q (a (k 1) aes)))
abbrev bbx:=(l (q ajk))
abbrev aac:=(m (-2) (v 9))
abbrev TO:=(m 2 (v 9))
abbrev Dp:=(m (-1) (v 9))
abbrev bf0:=(a (v 1) Dp)
abbrev aoF:=(m (-2) KU)
abbrev Mo:=(m (-1) (v 1))
abbrev a7z:=(a Mo (v 9))
abbrev an4:=(m 2 KU)
abbrev TY:=(m 2 (v 2))
abbrev d1A:=(a adK aaZ)
abbrev b8l:=(a (k 1) abd)
abbrev aco:=(v 40)
abbrev afR:=(m (-1) aco)
abbrev bDZ:=(q afR)
abbrev daz:=(a afR aaS)
abbrev b8m:=(m (-4) aco)
abbrev ape:=(l (q OH))
abbrev bwY:=(l (q aco))
abbrev ahj:=(m 4 (v 2))
abbrev agD:=(m 2 (v 5))
abbrev PZ:=(m (-1) OG)
abbrev Xy:=(m 2 (v 8))
abbrev afg:=(m (-2) (v 5))
abbrev aaG:=(m (-2) (v 8))
abbrev anC:=(m (-4) (v 2))
abbrev afq:=(m 2 (v 6))
abbrev afr:=(m (-2) (v 6))
abbrev Ly:=(m (-1) (v 4))
abbrev UR:=(m (-2) (v 2))
abbrev US:=(m (-1) OH)
abbrev Fd:=(m (-1) (v 7))
abbrev IQ:=(m (-1) (v 6))
abbrev faA:=(q (a (v 5) IQ))
abbrev aT8:=(l (o faA (q (v 5))))
abbrev Et:=(m (-1) (v 5))
abbrev faB:=(q (a (v 6) Et))
abbrev aEz:=(l (o faB (q (v 6))))
abbrev aH6:=(l (o (q Et) (q IQ)))
abbrev aGY:=(l (o (q (a (v 4) Fd)) (q (a (v 4) IQ))))
abbrev cHI:=(o (q (a (v 7) Ly)) (q (a (v 7) IQ)))
abbrev faC:=(q (a (v 6) Fd))
abbrev aAB:=(l (o (q (a (v 6) Ly)) faC))
abbrev aAC:=(q Oa)
abbrev bwZ:=(q aj9)
abbrev bf6:=(m 2 aco)
abbrev bqB:=(m (-2) aco)
abbrev aJs:=(m 6 (v 9))
abbrev aFM:=(m 4 Gq)
abbrev aJt:=(m 4 GE)
abbrev aV0:=(a Gu (v 3))
abbrev aFN:=(m 4 Ib)
abbrev aMx:=(m 4 Hk)
abbrev d1B:=(l (q (a Et aMx)))
abbrev aGZ:=(m 4 Ii)
abbrev d1C:=(l (q (a IQ aGZ)))
abbrev au5:=(m 4 Mb)
abbrev ayQ:=(m 4 KG)
abbrev d1D:=(l (q (a Fd ayQ)))
abbrev Mr:=(v 24)
abbrev Mw:=(m (-1) KG)
abbrev d1E:=(a Mw Ii)
abbrev cmy:=(a NW Ii)
abbrev Rm:=(k (-1))
abbrev bf7:=(a Rm PZ)
abbrev aH7:=(m (-4) Gq)
abbrev Nn:=(m (-1) Mr)
abbrev d1F:=(a Nw Nm)
abbrev bby:=(a Rm Hk)
abbrev d1G:=(a bby Ii)
abbrev GR:=(m (-1) Gq)
abbrev aH8:=(a Rm GR)
abbrev axh:=(l (o (q aH8) (q Gq)))
abbrev Nj:=(m (-1) LH)
abbrev bkL:=(a Rm Nj)
abbrev bkM:=(l (o (q bkL) (q LH)))
abbrev bkN:=(a Rm Nw)
abbrev aAD:=(l (o (q bkN) (q Hk)))
abbrev bD0:=(a Rm (v 0))
abbrev aT9:=(l (o (q MQ) (q bD0)))
abbrev bD1:=(q MT)
abbrev aUa:=(a Rm Ib)
abbrev b8n:=(q aUa)
abbrev ayR:=(l (o bD1 b8n))
abbrev aBz:=(a Rm (v 8))
abbrev b8o:=(l (o (q (a tX aah)) (q (a aBz Xa))))
abbrev MI:=(m (-1) MB)
abbrev a4i:=(a Rm MI)
abbrev bqC:=(l (o (q a4i) (q MB)))
abbrev MU:=(m (-1) Kw)
abbrev a7A:=(a Rm MU)
abbrev bkO:=(l (o (q a7A) (q Kw)))
abbrev aFO:=(a Rm Dj)
abbrev aV1:=(l (o (q DM) (q aFO)))
abbrev bkP:=(a (k 1) GR)
abbrev acs:=(k (-2))
abbrev bU6:=(a acs Gq)
abbrev bMk:=(l (o (q bkP) (q bU6)))
abbrev aFP:=(q MI)
abbrev aUb:=(a Rm MB)
abbrev bqD:=(l (o aFP (q aUb)))
abbrev OK:=(m (-1) La)
abbrev bf8:=(a Rm OK)
abbrev bMl:=(l (o (q bf8) (q La)))
abbrev axY:=(q Nj)
abbrev cmz:=(a Rm LH)
abbrev bU7:=(q cmz)
abbrev bw0:=(l (o axY bU7))
abbrev bU8:=(a acs GE)
abbrev bqE:=(l (o (q bbH) (q bU8)))
abbrev aMy:=(q Nm)
abbrev bqF:=(a Rm Ii)
abbrev bMm:=(q bqF)
abbrev aSd:=(l (o aMy bMm))
abbrev aDp:=(q OK)
abbrev a4j:=(a Rm La)
abbrev bU9:=(q a4j)
abbrev bqG:=(l (o aDp bU9))
abbrev LY:=(m (-1) Im)
abbrev aEA:=(q LY)
abbrev a7B:=(a Rm Im)
abbrev bMn:=(q a7B)
abbrev bVa:=(l (o aEA bMn))
abbrev b8p:=(a (k 2) LY)
abbrev acp:=(k (-3))
abbrev bMo:=(a acp Im)
abbrev faD:=(o (q b8p) (q bMo))
abbrev Kp:=(m (-1) KL)
abbrev a7C:=(a (k 1) Kp)
abbrev bVb:=(a acs KL)
abbrev d1H:=(o (q a7C) (q bVb))
abbrev aMz:=(a Rm GE)
abbrev bw1:=(a (k 1) OK)
abbrev d1I:=(a acs La)
abbrev d1J:=(o (q bw1) (q d1I))
abbrev bD2:=(a (k 3) Kp)
abbrev ahM:=(k (-4))
abbrev d1K:=(a ahM KL)
abbrev d1L:=(o (q bD2) (q d1K))
abbrev aka:=(k (-5))
abbrev daA:=(o (q (a (k 4) Nm)) (q (a aka Ii)))
abbrev bkQ:=(a (k 1) Me)
abbrev d1M:=(a (k 2) OK)
abbrev d1N:=(a acp La)
abbrev faE:=(o (q d1M) (q d1N))
abbrev au6:=(k (-7))
abbrev cHJ:=(o (q (a (k 6) Mw)) (q (a au6 KG)))
abbrev an5:=(k (-6))
abbrev hiT:=(o (q (a (k 5) LY)) (q (a an5 Im)))
abbrev a1i:=(a Rm Nn)
abbrev cHK:=(o (q a1i) (q Mr))
abbrev aCh:=(k 14)
abbrev aKP:=(k (-15))
abbrev faF:=(l (o (q (a aCh NW)) (q (a aKP Mb))))
abbrev cmA:=(a acs MT)
abbrev bw2:=(a (k 1) Ib)
abbrev d1O:=(a acs MI)
abbrev bqH:=(a (k 1) MB)
abbrev faG:=(l (o (q (a (k 6) LY)) (q (a au6 Im))))
abbrev amf:=(k (-8))
abbrev jVpr:=(o (q (a (k 7) LY)) (q (a amf Im)))
abbrev avA:=(k (-9))
abbrev hiV:=(o (q (a (k 8) Nm)) (q (a avA Ii)))
abbrev d1P:=(o (q (a (k 8) Kp)) (q (a avA KL)))
abbrev aEB:=(k (-10))
abbrev cHL:=(o (q (a (k 9) Il)) (q (a aEB GE)))
abbrev bf9:=(a Rm (v 2))
abbrev ac2:=(m 2 Hk)
abbrev adb:=(m (-2) Hk)
abbrev aQw:=(a Rm (v 9))
abbrev a7D:=(l (o (q Dp) (q aQw)))
abbrev faH:=(l (o (q (a (k 4) OK)) (q (a aka La))))
abbrev faI:=(o (q (a (k 9) Mw)) (q (a aEB KG)))
abbrev bga:=(a Rm Gq)
abbrev aQx:=(l (o (q GR) (q bga)))
abbrev bw3:=(k (-22))
abbrev faJ:=(l (o (q (a (k 21) NW)) (q (a bw3 Mb))))
abbrev bMp:=(q acN)
abbrev hiW:=(o (q (a (k 9) Nj)) (q (a aEB LH)))
abbrev aKQ:=(k 10)
abbrev aKR:=(k (-11))
abbrev d1Q:=(o (q (a aKQ Il)) (q (a aKR GE)))
abbrev faK:=(l (o (q (a (k 5) OK)) (q (a an5 La))))
abbrev aOu:=(k 11)
abbrev aQy:=(k (-12))
abbrev faL:=(l (o (q (a aOu LY)) (q (a aQy Im))))
abbrev aQz:=(k 12)
abbrev aV2:=(k (-13))
abbrev hiX:=(o (q (a aQz Kp)) (q (a aV2 KL)))
abbrev a1j:=(k (-14))
abbrev hiY:=(o (q (a (k 13) Nj)) (q (a a1j LH)))
abbrev aJu:=(k 15)
abbrev aYt:=(k (-16))
abbrev d1R:=(o (q (a aJu Il)) (q (a aYt GE)))
abbrev a1k:=(k (-17))
abbrev bw4:=(a Rm O3)
abbrev a4k:=(k (-18))
abbrev hiZ:=(o (q (a (k 17) Mw)) (q (a a4k KG)))
abbrev faM:=(l (o (q (a (k 17) Nj)) (q (a a4k LH))))
abbrev aMA:=(k 18)
abbrev aV3:=(k (-19))
abbrev hi5:=(o (q (a aMA Mw)) (q (a aV3 KG)))
abbrev hi8:=(o (q (a (k 17) Kp)) (q (a a4k KL)))
abbrev hjb:=(o (q (a aMA LY)) (q (a aV3 Im)))
abbrev bw5:=(a acs Ib)
abbrev bD3:=(k (-20))
abbrev faN:=(l (o (q (a (k 19) Nm)) (q (a bD3 Ii))))
abbrev bbz:=(k (-21))
abbrev jVp0:=(o (q (a (k 20) Nj)) (q (a bbz LH)))
abbrev hiI:=(o (q (a (k 20) Mw)) (q (a bbz KG)))
abbrev hiJ:=(o (q (a (k 20) LY)) (q (a bbz Im)))
abbrev faO:=(l (o (q (a (k 21) Nm)) (q (a bw3 Ii))))
abbrev aQA:=(k 22)
abbrev aYu:=(k (-23))
abbrev hiL:=(o (q (a aQA Nm)) (q (a aYu Ii)))
abbrev a7E:=(k (-24))
abbrev faP:=(l (o (q (a aQA LY)) (q (a aYu Im))))
abbrev hiM:=(o (q (a (k 23) Nm)) (q (a a7E Ii)))
abbrev aQB:=(k 24)
abbrev a4l:=(k (-25))
abbrev hiN:=(o (q (a aQB Nm)) (q (a a4l Ii)))
abbrev bkR:=(k (-26))
abbrev hiO:=(o (q (a (k 25) Nm)) (q (a bkR Ii)))
abbrev bgb:=(k (-27))
abbrev b8q:=(k (-28))
abbrev hiP:=(o (q (a (k 27) Il)) (q (a b8q GE)))
abbrev bqI:=(k (-30))
abbrev bVc:=(k (-29))
abbrev hiQ:=(o (q (a (k 28) Nm)) (q (a bVc Ii)))
abbrev d1S:=(a (k 2) MB)
abbrev d1T:=(o (q (a acp MI)) (q d1S))
abbrev aV4:=(a Rm Gu)
abbrev bgc:=(a (k 1) OG)
abbrev an6:=(m (-2) OG)
abbrev ams:=(m 2 OG)
abbrev bMq:=(a (k 1) Sj)
abbrev a4m:=(m (-4) OG)
abbrev bDP:=(a Rm Tx)
abbrev bkS:=(m 4 OG)
abbrev cmB:=(q (a Rc Tx))
abbrev d1U:=(a SG Sj)
abbrev jVGA:=(a Rm KL)
abbrev bMr:=(q jVGA)
abbrev aFQ:=(q OI)
abbrev faQ:=(l (o bMr aFQ))
abbrev awc:=(q Nn)
abbrev bqJ:=(a Rm LQ)
abbrev cmC:=(q bqJ)
abbrev aKS:=(a (k 1) Fd)
abbrev d1V:=(a (v 1) Gu)
abbrev b8r:=(a (k 3) Ly)
abbrev b8s:=(l (q (a (v 6) azL)))
abbrev d1W:=(a Ib Ii)
abbrev adV:=(m (-2) KG)
abbrev d1X:=(a aH5 Nm)
abbrev afw:=(m 2 KG)
abbrev bVd:=(l (q (v 7)))
abbrev aFR:=(m (-2) VZ)
abbrev aFS:=(m 2 VZ)
abbrev cHM:=(a abE VZ)
abbrev aCi:=(l (q OG))
abbrev axi:=(m 2 Vz)
abbrev d1i:=(a Ni Oe)
abbrev a7F:=(l (q aaW))
abbrev d1j:=(a (k 1) acN)
abbrev aoS:=(m (-2) (v 1))
abbrev bw6:=(a (k 1) aaZ)
abbrev apQ:=(l (q KL))
abbrev faR:=(q (a aaW OI))
abbrev faS:=(q (a acN Me))
abbrev d1k:=(l (q (a (v 0) O3)))
abbrev aV5:=(l (q aaS))
abbrev alS:=(m 4 (v 1))
abbrev ae9:=(m 2 (v 4))
abbrev adF:=(m 2 (v 7))
abbrev adG:=(m (-2) (v 4))
abbrev ac6:=(m (-2) (v 7))
abbrev au7:=(m (-4) (v 1))
abbrev ajU:=(m 2 (v 1))
abbrev aEC:=(a (v 4) Et)
abbrev cmD:=(q (v 4))
abbrev bw7:=(l (o (q aEC) cmD))
abbrev faT:=(l (o (q (a (v 6) IK)) faB))
abbrev cHN:=(o (q (a (v 5) IK)) faA)
abbrev bVe:=(l (q (a KL Nn)))
abbrev cmE:=(l (q (a Kp Mr)))
abbrev aJv:=(m 2 aaS)
abbrev faU:=(q (a abd afR))
abbrev faV:=(q (a adK aco))
abbrev cmF:=(m 15 KU)
abbrev d1l:=(m (-20) aaS)
abbrev a4o:=(m (-2) aaS)
abbrev aH9:=(m 4 Dj)
abbrev bVf:=(l (q (a IQ au5)))
abbrev cHO:=(a NW Hk)
abbrev d1m:=(a Nm Hk)
abbrev aSe:=(a Rm Oa)
abbrev jVY5:=(a aSe Lr)
abbrev aKT:=(m (-4) Dj)
abbrev aQC:=(a Rm DM)
abbrev aYv:=(l (o (q aQC) (q Dj)))
abbrev bVg:=(q aMz)
abbrev axj:=(l (o (q Il) bVg))
abbrev d1o:=(a OG aac)
abbrev aV6:=(a Rm (v 7))
abbrev aYw:=(a Rm Il)
abbrev aED:=(l (o (q aYw) (q GE)))
abbrev faW:=(l (o (q (a MT aeX)) (q (a aUa aeW))))
abbrev aYx:=(q Nw)
abbrev bVh:=(q bby)
abbrev aSf:=(l (o aYx bVh))
abbrev a7G:=(a (k 1) DM)
abbrev bDQ:=(a acs Dj)
abbrev bVi:=(l (o (q a7G) (q bDQ)))
abbrev cHP:=(a acs Hk)
abbrev a7H:=(l (o (q aKO) (q cHP)))
abbrev a4p:=(a Rm Ni)
abbrev cmG:=(l (o (q a4p) (q Lr)))
abbrev awd:=(q US)
abbrev bMs:=(a Rm OH)
abbrev bkT:=(q bMs)
abbrev cmH:=(l (o awd bkT))
abbrev faX:=(o (q (a acp Mw)) (q (a (k 2) KG)))
abbrev d1p:=(a Tx aag)
abbrev bkU:=(q abR)
abbrev aG0:=(m 2 Sj)
abbrev af8:=(v 45)
abbrev ai8:=(m (-1) af8)
abbrev aYy:=(q abE)
abbrev hiR:=(a (a (a abE af8) DM) tX)
abbrev bw8:=(a (k 1) Vz)
abbrev cmI:=(a (k 1) aaW)
abbrev bkV:=(m (-4) Sj)
abbrev aV7:=(m (-2) Sj)
abbrev bVj:=(m 4 Sj)
abbrev hjp:=(o (q (a adK (v 8))) (q (a adK aaW)))
abbrev afh:=(v 48)
abbrev ai9:=(m (-1) afh)
abbrev hjq:=(q (a (a acr (v 0)) ag2))
abbrev bVk:=(m (-4) afh)
abbrev hjr:=(q (a (a aiC MQ) ahK))
abbrev aEE:=(q Ni)
abbrev bVl:=(a Rm Rc)
abbrev faY:=(o aEE (q bVl))
abbrev bMt:=(a Rm Lr)
abbrev bVm:=(q bMt)
abbrev aCj:=(q PZ)
abbrev d1q:=(a Rm VZ)
abbrev d1r:=(o aCj (q d1q))
abbrev aKU:=(l (q aaZ))
abbrev aV8:=(q abW)
abbrev bMu:=(a Rm abW)
abbrev faZ:=(q (a bw6 Xa))
abbrev d2g:=(a abW aah)
abbrev aa7:=(m (-2) GE)
abbrev bVn:=(l (q (a (v 8) aa7)))
abbrev aaT:=(m 2 GE)
abbrev bMv:=(l (q (a aSc aaT)))
abbrev alT:=(v 47)
abbrev anm:=(m (-1) alT)
abbrev cmJ:=(l (q (a (v 5) aH4)))
abbrev aUc:=(m (-4) LH)
abbrev cHQ:=(a Ii KG)
abbrev aMB:=(a (k 1) Nm)
abbrev ajz:=(m (-2) Mr)
abbrev hjs:=(a (a (a Ii Mb) Ib) ajz)
abbrev ajV:=(m 2 Mr)
abbrev aBA:=(l (q Me))
abbrev bDR:=(m (-2) aca)
abbrev akb:=(v 46)
abbrev anD:=(m (-1) akb)
abbrev aG1:=(m 2 aca)
abbrev aqA:=(m (-2) Lr)
abbrev aoT:=(m 2 Lr)
abbrev aEF:=(l (q Sj))
abbrev a4q:=(m 2 af8)
abbrev cmK:=(l (q akb))
abbrev d2h:=(l (q afh))
abbrev hjt:=(q (a (a aca aac) MQ))
abbrev fa0:=(q (a a7z ams))
abbrev hju:=(a (a (a aes Ni) (v 8)) (v 2))
abbrev cHR:=(a (k 1) af6)
abbrev hjv:=(o bwZ (q (a aj9 aco)))
abbrev hjw:=(o bwZ (q (a d1t acr)))
abbrev d2i:=(l (q alT))
abbrev b8t:=(a ahM agD)
abbrev hjx:=(a (a (a b8t O3) Xy) ahj)
abbrev daB:=(a (k 4) afg)
abbrev hjy:=(a (a (a daB LQ) aaG) anC)
abbrev cHS:=(l (q (a Lr PZ)))
abbrev daC:=(l (q (a Ni OG)))
abbrev bgd:=(m 2 ajk)
abbrev a4r:=(m (-2) ajk)
abbrev cmL:=(l (q (a Et aGZ)))
abbrev aMC:=(m 4 LH)
abbrev cHT:=(a Nj Mb)
abbrev bVo:=(a Mw Mb)
abbrev bqK:=(l (o bMm aMy))
abbrev cmM:=(l (o (q bga) (q GR)))
abbrev ab5:=(m 2 Ii)
abbrev acS:=(m (-2) Ii)
abbrev ayS:=(m (-3) (v 3))
abbrev bbA:=(m 3 Hk)
abbrev axZ:=(m 3 (v 3))
abbrev bqL:=(m (-3) Hk)
abbrev aYz:=(m 3 Ib)
abbrev d2j:=(a Rm acr)
abbrev aV9:=(m (-3) Ib)
abbrev aJw:=(a Rm LY)
abbrev bw9:=(a Rm IQ)
abbrev a1l:=(a Rm MT)
abbrev abO:=(m 2 Ib)
abbrev acT:=(m (-2) Ib)
abbrev aWa:=(m 3 Mb)
abbrev bge:=(m (-3) Mb)
abbrev bxa:=(a Rm Sj)
abbrev a7I:=(a Rm NW)
abbrev cHU:=(a (k 3) tX)
abbrev aIa:=(m (-3) (v 2))
abbrev cHV:=(a ahM (v 8))
abbrev aCk:=(m 3 (v 2))
abbrev cmN:=(a Rm Ly)
abbrev aKV:=(m (-3) Ii)
abbrev aSg:=(m 3 Ii)
abbrev bVp:=(a (k 1) (v 2))
abbrev b8a:=(a acs Gu)
abbrev bxb:=(m (-3) LH)
abbrev bgf:=(m 3 LH)
abbrev aUd:=(a (k 1) Lr)
abbrev daD:=(a (k 2) aaG)
abbrev a1m:=(a Rm Nm)
abbrev daE:=(m (-3) aca)
abbrev ayT:=(a Rm tX)
abbrev avB:=(l (q KU))
abbrev bVq:=(a acp Lr)
abbrev a4s:=(m (-4) Mr)
abbrev cmO:=(a acs Lr)
abbrev b8b:=(a (k 3) Ni)
abbrev aYA:=(m 4 Mr)
abbrev daF:=(a (k 2) Ni)
abbrev cmP:=(a acp OG)
abbrev daG:=(l (q (a OG Ni)))
abbrev cHW:=(a (k 3) PZ)
abbrev daH:=(q (a PZ Lr))
abbrev aFT:=(q MU)
abbrev bbB:=(a (k 1) Et)
abbrev arT:=(m (-4) (v 9))
abbrev adr:=(m 2 Mb)
abbrev d2k:=(l (q (a a7G adr)))
abbrev aSh:=(a (k 1) Dp)
abbrev bVr:=(l (q (v 5)))
abbrev a7J:=(a (k 1) La)
abbrev d2l:=(l (q a7J))
abbrev atR:=(m (-2) Me)
abbrev aoU:=(m 2 Me)
abbrev cmQ:=(a Sj OI)
abbrev cmR:=(a Tx Me)
abbrev aq2:=(l (q Mr))
abbrev bqM:=(a (k 2) Kp)
abbrev aqo:=(l (q Kw))
abbrev abS:=(m (-2) (v 3))
abbrev d2m:=(a (v 4) OI)
abbrev d2n:=(l (q (a Rc MQ)))
abbrev daI:=(l (q (a SG (v 0))))
abbrev auE:=(m 2 Oe)
abbrev daJ:=(l (q (a VZ abW)))
abbrev axk:=(m (-2) Oe)
abbrev cmS:=(m 4 (v 8))
abbrev ap5:=(m 4 (v 9))
abbrev cHX:=(a Nw GE)
abbrev adP:=(m (-2) Mb)
abbrev bqN:=(m (-4) (v 8))
abbrev aQD:=(l (o (q a1m) (q Ii)))
abbrev a1n:=(a Rm Mw)
abbrev bkW:=(l (o (q a1n) (q KG)))
abbrev bkz:=(m (-4) OH)
abbrev bqO:=(m 4 OH)
abbrev hjz:=(a (a (a Ib Hk) GE) aeW)
abbrev aWb:=(a (k 1) Im)
abbrev bqP:=(a (k 2) Vk)
abbrev d2o:=(a (k 2) Nn)
abbrev hjA:=(q (a (a Me aaG) MQ))
abbrev avC:=(l (q La))
abbrev d2p:=(a (k 3) (v 2))
abbrev aUe:=(l (q VZ))
abbrev aUf:=(a (k 1) KL)
abbrev hjB:=(q (a (a (v 8) Kp) Vk))
abbrev fa1:=(l (q (a aUf Xa)))
abbrev daK:=(l (q (a Kp aah)))
abbrev daL:=(a Mr af4)
abbrev cHY:=(a Nn ahL)
abbrev hjC:=(o awc (q (a cHY OI)))
abbrev d2q:=(a OH OI)
abbrev d2r:=(a US Me)
abbrev a7K:=(a (k 1) OH)
abbrev cHZ:=(l (q (a a7K adb)))
abbrev d2s:=(l (q (a US ac2)))
abbrev a1o:=(a (k 1) KU)
abbrev daM:=(l (q (a a1o acS)))
abbrev fa2:=(q (a aQv axg))
abbrev aYB:=(m 8 GE)
abbrev hjD:=(q (a (a (a (k 7) Gu) (v 3)) aYB))
abbrev bqQ:=(m (-8) Ib)
abbrev hjE:=(q (a (a LH Tx) bqQ))
abbrev jVCj:=(q Kp)
abbrev hjF:=(o jVCj (o (q (a (v 8) Kp)) (q (a (a tX KL) aag))))
abbrev d2t:=(a tX MU)
abbrev hjG:=(q (a (a d2t aoT) Oe))
abbrev daN:=(a Me Ni)
abbrev d2u:=(a OI Lr)
abbrev cH0:=(l (q (a Xa La)))
abbrev cH2:=(l (q (a LY Mr)))
abbrev bVs:=(a (k 1) Ri)
abbrev bMw:=(l (q bVs))
abbrev bxc:=(l (q (a (a Lr aac) MQ)))
abbrev d2v:=(l (q (a (a Ni TO) (v 0))))
abbrev d2w:=(a bf0 aeW)
abbrev d2x:=(l (q (a a7z aeX)))
abbrev bVt:=(a Me Kp)
abbrev hjH:=(q (a (a bVt tX) UR))
abbrev d2y:=(a OI KL)
abbrev hjI:=(q (a (a d2y (v 8)) TY))
abbrev hjJ:=(a (a (a Ni Nj) (v 8)) (v 2))
abbrev hjL:=(q (a (a hjJ Hk) (v 1)))
abbrev an7:=(l (q LH))
abbrev hjM:=(q (a (a hjJ Ii) (v 1)))
abbrev d2z:=(a agD OK)
abbrev fa3:=(a (a d2z Xy) ahj)
abbrev fa4:=(a (a (a afg La) aaG) anC)
abbrev hjN:=(a (a (a (a (v 4) Ni) aeA) IK) (v 8))
abbrev hjO:=(a (a (a (a Ly Lr) afQ) (v 3)) tX)
abbrev d2A:=(a (v 7) Ni)
abbrev hjP:=(a (a (a d2A Nj) Tx) (v 8))
abbrev fa5:=(l (o aFP aGX))
abbrev d2B:=(l (q (a LH MI)))
abbrev d2C:=(l (q (a Nj MB)))
abbrev fa6:=(q (a Oe MQ))
abbrev d2D:=(l (q (a Ri (v 0))))
abbrev hjQ:=(q (a (a LY ams) Ni))
abbrev hjR:=(q (a (a Im an6) Lr))
abbrev fa7:=(q (a Sj SG))
abbrev d2E:=(l (q (a Tx Rc)))
abbrev d2F:=(m (-20) OG)
abbrev hjS:=(q (a (a (a (a (a (m 15 La) d2F) Xy) aJs) aoT) adr))
abbrev hjT:=(a (a (a alG PZ) (v 8)) (v 9))
abbrev a4t:=(m 3 La)
abbrev bDS:=(m 8 Mb)
abbrev hjU:=(a (a (a a4t aaG) bDS) am6)
abbrev daO:=(m 6 Mb)
abbrev a1p:=(m 4 La)
abbrev hjV:=(a (a (a a1p LY) (v 8)) adr)
abbrev fa8:=(q (a aV0 ayQ))
abbrev a7L:=(m (-8) GE)
abbrev hjW:=(q (a (a abS a7L) LQ))
abbrev aSi:=(m 8 Ib)
abbrev hjX:=(q (a (a Nj Sj) aSi))
abbrev hjY:=(q (a (a (a (a (a Rm agr) OG) Dp) adP) O3))
abbrev aYC:=(l (o (q a7I) (q Mb)))
abbrev bkA:=(a Rm Kp)
abbrev d2G:=(a (k 4) GR)
abbrev d2H:=(a aka Gq)
abbrev d2I:=(a acs DM)
abbrev bVu:=(a (k 1) Dj)
abbrev d2J:=(o (q d2I) (q bVu))
abbrev a1q:=(a (k 1) Mw)
abbrev daP:=(a acs KG)
abbrev bMx:=(l (o (q a1q) (q daP)))
abbrev hjZ:=(o (q (a ahM DM)) (q (a (k 3) Dj)))
abbrev d2K:=(o (q (a (k 5) Mo)) (q (a an5 (v 1))))
abbrev aIb:=(a Rm Dp)
abbrev aJx:=(l (o (q aIb) (q (v 9))))
abbrev fa9:=(o (q (a au6 Gu)) (q (a (k 6) (v 2))))
abbrev hj0:=(o (q (a aQB Et)) (q (a a4l (v 5))))
abbrev daQ:=(o (q cHU) (q cHV))
abbrev d2L:=(o (q (a (k 5) Mw)) (q (a an5 KG)))
abbrev bVv:=(k (-32))
abbrev hj3:=(o (q (a (k 46) LY)) (q (a (k (-47)) Im)))
abbrev cmT:=(k (-44))
abbrev cH3:=(a (k 2) Il)
abbrev bMy:=(l (o (q cH3) (q (a acp GE))))
abbrev d2M:=(a (a (k 3) Gu) (v 3))
abbrev b8c:=(k (-50))
abbrev bUV:=(k (-38))
abbrev aFU:=(q NW)
abbrev a7M:=(a Rm Mb)
abbrev bkB:=(q a7M)
abbrev aMD:=(l (o aFU bkB))
abbrev bbC:=(l (o (q aH5) (q bw5)))
abbrev daR:=(o (q (a (k 5) Il)) (q (a an5 GE)))
abbrev bxd:=(k (-35))
abbrev jVqm:=(o (q (a (k 34) Fd)) (q (a bxd (v 7))))
abbrev d2N:=(a acs (v 2))
abbrev cH4:=(a (k 1) Gu)
abbrev jVqn:=(o (q (a aOu Mw)) (q (a aQy KG)))
abbrev daS:=(o (q (a (k 4) tX)) (q (a aka (v 8))))
abbrev bkC:=(k (-33))
abbrev cH5:=(o (q (a (k 2) MT)) (q (a acp Ib)))
abbrev fba:=(o (q (a (k 7) Il)) (q (a amf GE)))
abbrev daT:=(a (k 4) Gu)
abbrev daU:=(a aka (v 2))
abbrev daV:=(a (k 2) Gu)
abbrev daW:=(a acp (v 2))
abbrev jVqo:=(o (q (a (k 48) Fd)) (q (a (k (-49)) (v 7))))
abbrev bgg:=(a (k 1) NW)
abbrev d2O:=(a acs Mb)
abbrev bkD:=(l (o (q bgg) (q d2O)))
abbrev d2P:=(a (k 2) NW)
abbrev bxe:=(l (o (q d2P) (q (a acp Mb))))
abbrev cH6:=(o (q (a (k 8) Il)) (q (a avA GE)))
abbrev daX:=(a cH4 (v 3))
abbrev daY:=(a d2N IK)
abbrev d2Q:=(a (k 3) MT)
abbrev d2R:=(o (q d2Q) (q (a ahM Ib)))
abbrev d2S:=(o (q (a aOu Il)) (q (a aQy GE)))
abbrev bMz:=(k (-36))
abbrev cmU:=(k (-41))
abbrev hj7:=(o (q (a aCh Il)) (q (a aKP GE)))
abbrev d2T:=(o (q (a (k 5) MT)) (q (a an5 Ib)))
abbrev hj8:=(o (q (a (k 17) Il)) (q (a a4k GE)))
abbrev d2U:=(o (q (a (k 6) MT)) (q (a au6 Ib)))
abbrev jVqr:=(o (q (a (k 20) Il)) (q (a bbz GE)))
abbrev bxf:=(k (-42))
abbrev cmV:=(k (-43))
abbrev hkc:=(o (q (a (k 229) Kp)) (q (a (k (-230)) KL)))
abbrev a7N:=(m (-3) KG)
abbrev aYD:=(m 3 KG)
abbrev d2V:=(o (q (a (k 21) Il)) (q (a bw3 GE)))
abbrev d2W:=(a amf Ib)
abbrev fbb:=(o (q (a (k 7) MT)) (q d2W))
abbrev hkd:=(o (q (a aEB DM)) (q (a (k 9) Dj)))
abbrev hke:=(o (q (a aKQ GR)) (q (a aKR Gq)))
abbrev fbc:=(o (q (a (k 4) Mw)) (q (a aka KG)))
abbrev daZ:=(o (q (a (k 2) Nm)) (q (a acp Ii)))
abbrev da7:=(o (q (a aQy DM)) (q (a aOu Dj)))
abbrev cmW:=(a acs Ii)
abbrev a7O:=(l (o (q aMB) (q cmW)))
abbrev bbD:=(a Rm US)
abbrev d2X:=(o (q (a (k 13) Il)) (q (a a1j GE)))
abbrev hkf:=(o (q (a (k 81) GR)) (q (a (k (-82)) Gq)))
abbrev fbd:=(l (o (q (a (k 19) Il)) (q (a bD3 GE))))
abbrev d2Y:=(a aFO GR)
abbrev d2Z:=(a DM Gq)
abbrev bxg:=(a (k 1) (v 8))
abbrev fbe:=(a (a Lr Ri) Gq)
abbrev b8d:=(a (k 3) LY)
abbrev a4u:=(m (-4) MB)
abbrev bMA:=(m (-8) Hk)
abbrev ate:=(l (q Im))
abbrev b8e:=(l (q (a Xa KL)))
abbrev da8:=(a (k 1) SG)
abbrev cmX:=(l (q da8))
abbrev d21:=(l (q (a (a Me aac) MQ)))
abbrev hkg:=(q (a (a OI TO) (v 0)))
abbrev hkk:=(q (a (a Oe US) GR))
abbrev jVqy:=(a (a (a OI MU) (v 8)) (v 2))
abbrev bqR:=(a acs (v 8))
abbrev cH7:=(a (k 1) US)
abbrev aUg:=(q O3)
abbrev fbf:=(q (a abD aaZ))
abbrev bqS:=(m 3 KL)
abbrev bkF:=(m 8 LH)
abbrev a4v:=(m 4 KL)
abbrev a7P:=(m 4 MB)
abbrev bqT:=(m 8 Hk)
abbrev d22:=(a (k 7) Ni)
abbrev b8f:=(a Rm Me)
abbrev b8g:=(q b8f)
abbrev ax2:=(q Mw)
abbrev bbE:=(a Rm KG)
abbrev bDT:=(q bbE)
abbrev bDU:=(l (o ax2 bDT))
abbrev bkG:=(a (k 1) LY)
abbrev bDV:=(a acs Im)
abbrev cmY:=(k (-34))
abbrev hko:=(o (q (a aKP Gu)) (q (a aCh (v 2))))
abbrev d23:=(o (q (a aOu MI)) (q (a aQy MB)))
abbrev hjc:=(o (q (a (k 17) MU)) (q (a a4k Kw)))
abbrev hjd:=(o (q (a (k 13) MI)) (q (a a1j MB)))
abbrev b8h:=(l (o (q (a (k 2) Nw)) (q (a acp Hk))))
abbrev hje:=(o (q (a (k 8) MT)) (q (a avA Ib)))
abbrev hjf:=(o (q (a (k 4) MI)) (q (a aka MB)))
abbrev fbg:=(l (o (q (a aKQ MI)) (q (a aKR MB))))
abbrev hjg:=(o (q (a (k 17) MI)) (q (a a4k MB)))
abbrev cmZ:=(l (o (q (a (k 3) Nw)) (q (a ahM Hk))))
abbrev hjh:=(o (q (a (k 4) Nw)) (q (a aka Hk)))
abbrev hji:=(o (q (a (k 13) MT)) (q (a a1j Ib)))
abbrev fbh:=(l (o (q (a aCh MT)) (q (a aKP Ib))))
abbrev cm5:=(l (o (q (a (k 5) Nw)) (q (a an5 Hk))))
abbrev bgh:=(a Rm IK)
abbrev hjm:=(o (q (a (k 17) MT)) (q (a a4k Ib)))
abbrev fbi:=(l (o (q KG) (q a1n)))
abbrev hjn:=(o (q (a (k 6) Nw)) (q (a au6 Hk)))
abbrev hjo:=(o (q (a (k 7) Nw)) (q (a amf Hk)))
abbrev bDW:=(k (-31))
abbrev hkC:=(o (q (a aOu MT)) (q (a aQy Ib)))
abbrev hkD:=(o (q (a ahM Nm)) (q (a (k 3) Ii)))
abbrev hkE:=(o (q (a (k 41) MI)) (q (a bxf MB)))
abbrev hkF:=(o (q (a (k 23) MT)) (q (a a7E Ib)))
abbrev hkG:=(o (q (a aQA MT)) (q (a aYu Ib)))
abbrev fbj:=(l (o (q (a aOu Nw)) (q (a aQy Hk))))
abbrev bMa:=(m (-3) MB)
abbrev bDX:=(m 3 MB)
abbrev fbk:=(q (a Kp aag))
abbrev a7Q:=(m (-3) LQ)
abbrev cm6:=(m 3 LQ)
abbrev d24:=(m (-7) Ib)
abbrev cH8:=(o bVh aYx)
abbrev aeU:=(m 2 (v 3))
abbrev bDY:=(a Rm Oe)
abbrev bUW:=(a Rm TY)
abbrev d25:=(a (k 2) KL)
abbrev bUX:=(m (-5) La)
abbrev d26:=(a acp Kp)
abbrev cm7:=(m 5 La)
abbrev cm8:=(a (k 1) MQ)
abbrev hkH:=(b 1 (l (q (a cm8 TY))) (b 2 (l (q (a (a (a (a (a (k 6) aeU) Ly) (v 0)) (v 1)) (v 5)))) (l (q (a (a (a (a (a amf abS) (v 4)) Mo) UR) Et)))))
abbrev cH9:=(l (q (a Mw TO)))
abbrev fbl:=(o axY (q (a (a Nj afw) Kp)))
abbrev fbm:=(q (a MB axg))
abbrev fbn:=(q (a (a (a MB adV) Fd) Hk))
abbrev fal:=(q (a MI ayQ))
abbrev fam:=(a (a (a MI afw) (v 7)) Nw)
abbrev da9:=(l (q (a Kw MI)))
abbrev cIa:=(q (a MU MB))
abbrev cIb:=(o (q (a MU (v 7))) cIa)
abbrev d1Y:=(a (k 1) Mo)
abbrev d1Z:=(l (q (a (a d1Y Gu) aag)))
abbrev jVZ2:=(l (q (a (v 3) Xa)))
abbrev dba:=(l (q (a (v 7) aa7)))
abbrev cm9:=(l (q (a aKS aaT)))
abbrev atY:=(l (q Hk))
abbrev fao:=(a (a (a (v 7) Hk) agr) US)
abbrev cIc:=(l (q (a (a (a Fd Nw) alG) OH)))
abbrev cId:=(l (q (a (a KL OK) acT)))
abbrev hkI:=(q (a (a Kp La) abO))
abbrev aqp:=(l (q KG))
abbrev cIe:=(l (q (a aac Ii)))
abbrev cIf:=(l (q (a NW LH)))
abbrev bMb:=(l (q cH7))
abbrev cIg:=(l (q (a (a La aaG) MQ)))
abbrev cIh:=(l (q (a LY Kw)))
abbrev arU:=(l (q Ib))
abbrev cna:=(l (q (a (a (a ae9 Nm) adF) alS)))
abbrev cnb:=(l (q (a (a (a adG Ii) ac6) au7)))
abbrev cIi:=(l (q (a (a (a (a d2z acT) Mb) adF) alS)))
abbrev cIj:=(l (q (a (a (a (a (a (v 3) OK) acT) Gu) (v 7)) ajU)))
abbrev hkJ:=(q (a (a (a (a (a IK La) abO) (v 2)) Fd) aoS))
abbrev cIk:=(l (q (a (a (a (a (a (v 6) OK) MT) Oa) (v 7)) (v 1))))
abbrev hkK:=(q (a (a (a (a (a IQ La) Ib) KU) Fd) Mo))
abbrev bMc:=(l (o (q Ly) (q Et)))
abbrev jVZ3:=(l (q (a OH MQ)))
abbrev bUY:=(l (q (a US (v 0))))
abbrev bUZ:=(l (q (a KU Ni)))
abbrev d2a:=(l (q (a IK aah)))
abbrev cIl:=(a acs (v 6))
abbrev bxh:=(a (k 1) Ly)
abbrev faq:=(l (o (q IQ) (o (q cIl) (q bxh))))
abbrev hkL:=(a (a (a (a (a (a a1m (v 8)) agr) Fd) aaT) Oa) TY)
abbrev bD4:=(a Rm Mo)
abbrev bU0:=(l (o (q bD4) (q (v 1))))
abbrev bMd:=(a Rm Fd)
abbrev aEG:=(m (-3) (v 1))
abbrev ah2:=(m 3 (v 1))
abbrev d2b:=(o (q (a aMz OK)) (q (a Il La)))
abbrev hkM:=(o (q (a (a (a (a (a (a bD4 (v 2)) DM) Ib) La) Fd) GR)) (q (a (a (a (a (a d1V Dj) MT) OK) (v 7)) Gq)))
abbrev d2c:=(b 1 cH9 (l fbl))
abbrev d2d:=(o (q (a a4i ayQ)) (q fam))
abbrev dbb:=(l (q (a Im alS)))
abbrev fas:=(l (o axY (q (a (a Nj afw) Nn))))
abbrev fat:=(a (a (a (v 7) Hk) af7) Oa)
abbrev fau:=(a (a (a Fd Nw) ai6) KU)
abbrev fav:=(q (a (a Mr LY) acT))
abbrev dbc:=(a Nn Im)
abbrev bkH:=(a (k 1) Oa)
abbrev bU1:=(l (q bkH))
abbrev faw:=(a (a Im aaG) MQ)
abbrev hkN:=(q (a (a LY Xy) (v 0)))
abbrev fax:=(q (a Kp Kw))
abbrev cnc:=(l fax)
abbrev dbd:=(l (q (a aUf ahj)))
abbrev fby:=(q (a KL alS))
abbrev hkO:=(a (a (a ahM ae9) Nm) adF)
abbrev hkP:=(a (a (a (k 4) adG) Ii) ac6)
abbrev fbz:=(a (a (a (a (a agD LY) acT) Mb) adF) alS)
abbrev fbA:=(q (a (a (a (a (a (v 3) LY) acT) Gu) (v 7)) ajU))
abbrev hkQ:=(q (a (a (a (a (a IK Im) abO) (v 2)) Fd) aoS))
abbrev hkR:=(q (a (a (a (a (a (v 6) LY) MT) Ni) (v 7)) (v 1)))
abbrev hkS:=(q (a (a (a (a (a IQ Im) Ib) Lr) Fd) Mo))
abbrev hkT:=(o (q (a (v 5) Ly)) (q (v 5)))
abbrev d2e:=(l (q (a KU MQ)))
abbrev dbe:=(l (q (a Oa (v 0))))
abbrev d2f:=(l (q (a Vk OH)))
abbrev d3h:=(a aMz LY)
abbrev d3i:=(a Il Im)
abbrev cIm:=(a Rm (v 1))
abbrev cIn:=(l (q (a NW Xy)))
abbrev d3j:=(a KG adP)
abbrev d3k:=(a Mw adr)
abbrev hkU:=(q (a (a acp LH) azL))
abbrev cIo:=(a acs LH)
abbrev d3l:=(a (k 3) Nj)
abbrev cnd:=(q (a d3l au5))
abbrev dbf:=(a (k 2) Nj)
abbrev hkV:=(a (a (a dbf adr) (v 6)) MT)
abbrev cne:=(a acp MB)
abbrev d3m:=(l (q (a MB Nj)))
abbrev cng:=(a (k 3) MI)
abbrev d3n:=(q (a MI LH))
abbrev hkW:=(o (q (a cng (v 6))) d3n)
abbrev cIp:=(l (q (a (v 6) Xa)))
abbrev a4w:=(a (k 1) IQ)
abbrev cIq:=(l (q (a a4w aah)))
abbrev hkX:=(q (a (a (a IQ MT) alG) OH))
abbrev au8:=(l (q Mb))
abbrev fbB:=(q (a daD Hk))
abbrev hkY:=(q (a (a (k 2) Nm) KG))
abbrev hkZ:=(q (a (a La ac6) MQ))
abbrev cHy:=(q (a LY MB))
abbrev aSj:=(l (q GE))
abbrev fbC:=(q (a US Kw))
abbrev fbD:=(a (a adG Hk) afr)
abbrev bU2:=(a acs MB)
abbrev hk5:=(a (a (a bU2 adV) Fd) Hk)
abbrev cnh:=(a (k 2) MI)
abbrev fbE:=(l (o (q (a cng ayQ)) (q (a (a (a cnh afw) (v 7)) Nw))))
abbrev dbg:=(a acp Kw)
abbrev d3o:=(a (k 3) MU)
abbrev fbF:=(l (o (q (a d3o (v 7))) cIa))
abbrev bU3:=(a (k 1) Hk)
abbrev fbG:=(q (a (a (k 2) aac) Ii))
abbrev fbH:=(q (a d2P LH))
abbrev bU4:=(l (o (q cmN) cmD))
abbrev dbh:=(o (q aJw) (q Im))
abbrev d3p:=(a Fd aaT)
abbrev d3q:=(a aV6 aa7)
abbrev cHz:=(a acs Nm)
abbrev cni:=(a (k 1) Ii)
abbrev fbI:=(o (q cHz) (q cni))
abbrev d3r:=(o (q (a (k 3) NW)) (q (a ahM Mb)))
abbrev d3s:=(o (q (a (k 2) Mo)) (q (a acp (v 1))))
abbrev d3t:=(a aV6 Il)
abbrev d3u:=(a Fd GE)
abbrev dbi:=(l (q (a bxh aag)))
abbrev fbJ:=(l (q (a (a (a (a bbB Ib) Oa) aoS) aah)))
abbrev hk6:=(b 7 (b 6 dbi fbJ) (b 8 cm9 (b 9 bVd atY)))
abbrev fbK:=(q (a (v 2) Ii))
abbrev d3v:=(l (q (a (a (a (a (a afg La) abO) NW) ac6) au7)))
abbrev d3w:=(l (q (a (a Vk (v 5)) Mr)))
abbrev d3x:=(l (q (a (a (a (a (a (v 5) MT) KU) ajU) Xa) Mr)))
abbrev hk7:=(a (a (a (a (a a1m Mb) Xy) OK) (v 7)) aa7)
abbrev aYE:=(a Rm Et)
abbrev hk8:=(o (q (a (a (a (a (a aYE Ib) (v 4)) La) NW) tX)) (q (a (a (a (a (a (v 5) MT) Ly) OK) Mb) (v 8))))
abbrev dbj:=(a OK (v 8))
abbrev bqU:=(a Rm (v 4))
abbrev d3y:=(a acs (v 4))
abbrev hk9:=(a (a (a (a (a (a an5 Nm) Mb) Xy) OK) (v 7)) aa7)
abbrev dbk:=(a (k 1) (v 1))
abbrev hla:=(q (a (a dbk Dj) GE))
abbrev dbm:=(a acs Mo)
abbrev hlb:=(q (a (a dbm DM) Il))
abbrev d3z:=(a acs GR)
abbrev dbo:=(a (k 1) Gq)
abbrev fbL:=(o (q d3z) (q dbo))
abbrev fbM:=(l (q (a (a Im agr) OG)))
abbrev d3A:=(o aEA (q (a (a LY alG) PZ)))
abbrev b8i:=(l (q (a a7J Vk)))
abbrev bVw:=(l (q (a OK aag)))
abbrev dbp:=(l (q (a (a (a KL PZ) Dj) (v 8))))
abbrev d3B:=(o jVCj (q (a (a (a Kp OG) DM) tX)))
abbrev dbq:=(l (q (a aUf aa7)))
abbrev d3C:=(q (a Kp aaT))
abbrev jVrf:=(b 8 (l d3B) (b 9 dbq (l d3C)))
abbrev fbN:=(q (a (a (a Mr PZ) Dj) MB))
abbrev fbO:=(o awc (q (a (a (a Nn OG) DM) MI)))
abbrev a7R:=(a (k 1) Mr)
abbrev d3D:=(l (q (a a7R acT)))
abbrev hld:=(b 14 d3D (l (q (a Nn abO))))
abbrev dbr:=(l (q (a US KG)))
abbrev d3E:=(l (q (a US LH)))
abbrev fbP:=(q (a OH Mw))
abbrev dal:=(o fbP (q (a OH Nj)))
abbrev hlf:=(b 16 dbr (b 17 d3E (l dal)))
abbrev dam:=(l (q (a (a LH Ri) adb)))
abbrev aFV:=(a (v 3) Ly)
abbrev dan:=(l (q (a aFV (m (-32) Ii))))
abbrev amG:=(l (q MB))
abbrev dao:=(a (v 8) MB)
abbrev hlg:=(q (a (a dao aoF) OI))
abbrev b8j:=(a tX MI)
abbrev dap:=(l (q (a (a b8j an4) Me)))
abbrev d3F:=(a OG Oa)
abbrev daq:=(l (q (a d3F adV)))
abbrev d3G:=(a PZ KU)
abbrev cHA:=(l (q (a d3G afw)))
abbrev dar:=(l (q (a OK ams)))
abbrev fbQ:=(q (a MU Im))
abbrev bMe:=(a (k 1) OI)
abbrev bMf:=(l (q bMe))
abbrev agT:=(l (q (v 0)))
abbrev bVx:=(l (q (a (a KU aac) MQ)))
abbrev das:=(l (q (a (a Oa TO) (v 0))))
abbrev d3H:=(a Gu (v 9))
abbrev dat:=(l (q (a d3H afQ)))
abbrev cHB:=(q (a (a OG OK) DM))
abbrev fbR:=(o cHB (q (a (a (a OG OK) tX) abS)))
abbrev fbS:=(l (o cHB (q (a (a (a PZ La) (v 8)) aeU))))
abbrev dau:=(l (q (a (a (a (a (a Oa Mw) (v 8)) (v 3)) GE) (v 2))))
abbrev fbT:=(l (o ax2 (q (a dbj TY))))
abbrev dbC:=(l (q (a (a (a (a (a afq Oa) adV) Kw) Xy) ag2)))
abbrev d3I:=(a afr KU)
abbrev dbD:=(l (q (a (a (a (a d3I afw) MU) aaG) ahK)))
abbrev hlh:=(a (a (a (v 5) Oa) adV) Ly)
abbrev dbE:=(l (q (a (a hlh (v 8)) aeU)))
abbrev hli:=(a (a (a Et KU) afw) (v 4))
abbrev dbF:=(l (q (a (a hli tX) abS)))
abbrev cHC:=(a (v 7) Oa)
abbrev dbG:=(l (q (a (a (a (a cHC Mw) O3) (v 8)) (v 3))))
abbrev bgi:=(l (o (q (a (v 5) Fd)) faA))
abbrev bgj:=(l (o faB faC))
abbrev cHD:=(o axY (q Oe))
abbrev cHE:=(o axY aDo)
abbrev fbU:=(q (a (a (a Mw (v 3)) Ib) (v 1)))
abbrev dbH:=(l (q (a (a Dp arS) (v 1))))
abbrev dbI:=(l (q (a (a Nj Oe) ac2)))
abbrev aKW:=(a IK (v 4))
abbrev dbJ:=(m 32 Ii)
abbrev dbK:=(l (q (a aKW dbJ)))
abbrev dbL:=(l (q (a azL Lr)))
abbrev bkI:=(a Rm Kw)
abbrev fbV:=(q (a (a (a (a (a bkI (v 9)) Oa) Xa) Mo) (m (-5) Lr)))
abbrev hlj:=(o (q (a (k 21) DM)) (q (a bw3 Dj)))
abbrev fbW:=(l (o (q (a aJu DM)) (q (a aYt Dj))))
abbrev dbM:=(o (q (a dbf au5)) hkU)
abbrev d3J:=(o aEE bVm)
abbrev d3K:=(o (q (a (k 7) Mw)) (q (a amf KG)))
abbrev hlk:=(o (q (a bf8 aag)) (q (a La Vk)))
abbrev hll:=(o (q (a (k 4) Ni)) (q (a aka Lr)))
abbrev hlm:=(q (a (a bw1 (v 8)) TY))
abbrev hln:=(o (q (a Nj au5)) (q (a cmz azL)))
abbrev bqV:=(a (k 1) MU)
abbrev cHF:=(a acs Kw)
abbrev d3L:=(o (q bqV) (q cHF))
abbrev b8E:=(l (o (q bgh) (q (v 3))))
abbrev hlp:=(o (q (a cmV Ly)) (q (a (k 42) (v 4))))
abbrev d3M:=(o (q aSe) (q KU))
abbrev d3N:=(o (q (a aKQ Mw)) (q (a aKR KG)))
abbrev hlq:=(o (q (a (k 6) DM)) (q (a au6 Dj)))
abbrev hlr:=(o (q (a (k 4) MU)) (q (a aka Kw)))
abbrev a1r:=(a (k 1) Nj)
abbrev bVy:=(l (o (q a1r) (q cIo)))
abbrev d3O:=(a (k 2) IK)
abbrev d3P:=(a acp (v 3))
abbrev d3Q:=(o (q d3O) (q d3P))
abbrev hls:=(b 1 ate (b 2 fbM (l d3A)))
abbrev d3R:=(o (q (a (k 3) Mo)) (q (a ahM (v 1))))
abbrev b8F:=(a acs KU)
abbrev d3S:=(o (q bkH) (q b8F))
abbrev hlu:=(o (q (a aKR IK)) (q (a aKQ (v 3))))
abbrev bqW:=(a (k 1) Ni)
abbrev hlv:=(o (q (a (k 16) DM)) (q (a a1k Dj)))
abbrev hlw:=(a (a (a a7R PZ) Dj) MB)
abbrev hlx:=(a (a (a a1i OG) DM) MI)
abbrev bMg:=(l (q bqH))
abbrev dbN:=(a (k 2) MU)
abbrev a7S:=(a Rm OG)
abbrev hly:=(a (a (a a7S OK) tX) abS)
abbrev aYF:=(a (k 1) PZ)
abbrev hlz:=(a (a (a aYF La) (v 8)) aeU)
abbrev hkr:=(a (a (a a1q (v 3)) Ib) (v 1))
abbrev hks:=(q (a (a (a (a (a dbg (v 9)) Oa) Xa) Mo) (m (-5) Lr)))
abbrev aWc:=(a Rm (v 6))
abbrev cHG:=(o (q IQ) (q aWc))
abbrev bD5:=(a acp KL)
abbrev aME:=(a Rm (v 5))
abbrev d3T:=(a (k 1) (v 3))
abbrev fbX:=(o (q (a acs IK)) (q d3T))
abbrev hkt:=(o (q (a (k 2) IQ)) (q (a acp (v 6))))
abbrev cHH:=(a acs (v 7))
abbrev dbO:=(o (q aKS) (q cHH))
abbrev hku:=(o (q (a a1i abO)) (q (a Mr acT)))
abbrev jVr4:=(o (q (a (a (a (a (a (a (a (a (a (a (k 1) abS) IQ) tX) Gq) adr) KG) MU) OH) KU) aoT)) (q (a (a (a (a (a (a (a (a (a (a acs aeU) (v 6)) (v 8)) GR) adP) Mw) Kw) US) Oa) aqA)))
abbrev cnj:=(a (k 2) DM)
abbrev b8G:=(a acp Dj)
abbrev b8H:=(l (o (q cnj) (q b8G)))
abbrev d3U:=(a (k 2) GR)
abbrev dbP:=(a acp Gq)
abbrev fbY:=(o (q d3U) (q dbP))
abbrev dbQ:=(a (k 3) GR)
abbrev dbR:=(a ahM Gq)
abbrev bgk:=(a (k 1) Nn)
abbrev cIB:=(a acs Mr)
abbrev hkx:=(o (q d3l) (q (a ahM LH)))
abbrev axl:=(l (o (q a1l) (q Ib)))
abbrev d3V:=(o (q (a (k 3) Il)) (q (a ahM GE)))
abbrev hky:=(o (q (a bkA aaT)) (q (a KL aa7)))
abbrev hkz:=(o (q (a (k 2) MQ)) (q (a acp (v 0))))
abbrev fbZ:=(o (q (a acp IK)) (q (a (k 2) (v 3))))
abbrev bVz:=(a (k 3) Oa)
abbrev dbS:=(a ahM KU)
abbrev hkA:=(o (q (a aCh Mo)) (q (a aKP (v 1))))
abbrev hkB:=(o (q (a (k 7) tX)) (q (a amf (v 8))))
abbrev hlK:=(o (q (a aOu Kp)) (q (a aQy KL)))
abbrev hlL:=(o (q (a aKQ Kp)) (q (a aKR KL)))
abbrev d3W:=(o (q (a (k 2) tX)) (q (a acp (v 8))))
abbrev fb0:=(q (a bgc aa7))
abbrev d3X:=(a PZ aaT)
abbrev aYG:=(a (k 1) Rc)
abbrev aIc:=(m (-16) Ii)
abbrev bD6:=(a aKS IQ)
abbrev fb1:=(q (a aKS afw))
abbrev d3Y:=(a (a (k 63) Ly) (v 5))
abbrev aWd:=(m (-4) La)
abbrev aQE:=(q Tx)
abbrev bqX:=(l (q Dj))
abbrev d3Z:=(a DM US)
abbrev fb2:=(q (a aa7 KU))
abbrev b8I:=(a IK Gq)
abbrev d30:=(a abR Kp)
abbrev d31:=(a acN aaZ)
abbrev axm:=(m 4 (v 5))
abbrev jVav:=(a PZ Dj)
abbrev bMh:=(l (q af6))
abbrev anE:=(m 4 (v 4))
abbrev aoG:=(m (-4) (v 4))
abbrev bVA:=(l (o (q (a (v 7) tX)) (q (v 7))))
abbrev b8J:=(l (o (q (a (v 6) Dp)) (q (a (v 6) tX))))
abbrev bMi:=(l (o (q (a (v 8) IQ)) (q (a (v 8) Dp))))
abbrev bMj:=(l (q (a GR (v 1))))
abbrev bMB:=(l (q (a (v 1) Gq)))
abbrev dbT:=(m 6 KU)
abbrev bqY:=(m (-4) Lr)
abbrev a1s:=(m (-2) abd)
abbrev cnk:=(m 11 Gq)
abbrev cnl:=(m (-4) aaS)
abbrev aEH:=(a Ly (v 5))
abbrev bD7:=(m 16 Ii)
abbrev bkJ:=(a (v 7) (v 6))
abbrev hlM:=(q (a (a bkJ adP) acr))
abbrev cIC:=(a Dp (v 8))
abbrev bD8:=(m (-3) Lr)
abbrev dbU:=(a (m 7 KU) bD8)
abbrev bMC:=(m (-6) abd)
abbrev hlN:=(a (m 38 KU) (m (-21) Lr))
abbrev d33:=(m (-43) abd)
abbrev cnm:=(m (-10) Gq)
abbrev aWe:=(m 38 (v 1))
abbrev bMD:=(m (-31) (v 4))
abbrev cID:=(m 5 KU)
abbrev b8K:=(m (-4) abd)
abbrev bbF:=(m 3 Gq)
abbrev dbV:=(m 3 aaS)
abbrev aJy:=(m 6 (v 1))
abbrev dbW:=(m 4 acr)
abbrev bVB:=(m (-8) Lr)
abbrev cIE:=(m 16 Hk)
abbrev a4x:=(m 10 (v 1))
abbrev bVC:=(m (-12) (v 4))
abbrev dbX:=(m 4 af6)
abbrev b8L:=(m (-8) KU)
abbrev bgl:=(m 4 Lr)
abbrev cnn:=(m (-6) (v 1))
abbrev cmm:=(m 5 (v 4))
abbrev bqZ:=(a (k 1) MI)
abbrev hlO:=(o (q (a bU2 agC)) (q (a bqZ ajI)))
abbrev b8M:=(a Rm abD)
abbrev aSk:=(m (-3) (v 5))
abbrev b8N:=(m (-2) af6)
abbrev a1t:=(m 3 (v 5))
abbrev bbG:=(m 2 af6)
abbrev hlP:=(o (q (a Fd afw)) (q (a aV6 adV)))
abbrev bME:=(a bqU Et)
abbrev bq0:=(m (-3) La)
abbrev hlQ:=(o (q (a aKQ Nn)) (q (a aKR Mr)))
abbrev bVD:=(q bkI)
abbrev bkX:=(l (q abd))
abbrev aEI:=(m (-2) Rc)
abbrev apA:=(v 52)
abbrev bD9:=(q adK)
abbrev aBx:=(m 2 Rc)
abbrev aCl:=(m (-1) apA)
abbrev dbY:=(a (k 1) ajk)
abbrev d34:=(a (k 1) af8)
abbrev a7T:=(m (-4) Rc)
abbrev dbZ:=(a Rm ai8)
abbrev bEa:=(m 4 Rc)
abbrev apR:=(v 56)
abbrev aAE:=(m (-1) apR)
abbrev b8O:=(q a7S)
abbrev aWf:=(q abD)
abbrev fb3:=(l (o b8O aWf))
abbrev bq1:=(a Rm aaZ)
abbrev d35:=(o aFQ (q bq1))
abbrev db7:=(o b8g aV8)
abbrev cmn:=(a (k 1) Tx)
abbrev bxi:=(a (k 1) aaS)
abbrev bMF:=(a Rm abR)
abbrev aMF:=(l (q Vz))
abbrev db8:=(a aaW PZ)
abbrev d36:=(l (q (a Dj adV)))
abbrev d27:=(l (q (a a7G afw)))
abbrev bkY:=(m (-8) LH)
abbrev cIF:=(l (q (a aEC bkY)))
abbrev bEb:=(m (-16) MB)
abbrev d28:=(l (q (a aEC bEb)))
abbrev alU:=(v 55)
abbrev apB:=(m (-1) alU)
abbrev bVE:=(q aiC)
abbrev hlR:=(q (a aEC (m (-32) Mr)))
abbrev a4y:=(m (-4) KU)
abbrev arV:=(v 49)
abbrev bbI:=(m (-2) afh)
abbrev fb4:=(a (a Dj LQ) bbI)
abbrev aCm:=(v 54)
abbrev aT2:=(m (-1) aCm)
abbrev bgm:=(m 2 afh)
abbrev hlS:=(a (a (a DM O3) bgm) aCm)
abbrev d29:=(a apA ai9)
abbrev db9:=(a aCl afh)
abbrev bMG:=(m 2 apA)
abbrev d3a:=(a Tx abd)
abbrev dca:=(l (q aCm))
abbrev fb5:=(q (a (k 1) aT2))
abbrev dcb:=(l (q apR))
abbrev hlT:=(q (a (a afh Xa) MQ))
abbrev hlU:=(q (a (a ai9 aah) (v 0)))
abbrev hlV:=(q (a (a (a apA SG) DM) adG))
abbrev fb6:=(a (a (a ai9 PZ) Dj) (v 4))
abbrev hlW:=(q (a (a fb6 Lr) (v 3)))
abbrev alV:=(v 50)
abbrev arW:=(m (-1) alV)
abbrev d3b:=(a (k 1) alV)
abbrev akc:=(v 51)
abbrev aqB:=(m (-1) akc)
abbrev d3c:=(l (q (a (v 0) abW)))
abbrev d3d:=(l (q (a MQ aaZ)))
abbrev dcc:=(l (q akc))
abbrev hlX:=(q (a (a da8 Dj) aeU))
abbrev cIG:=(l (q alU))
abbrev hlY:=(q (a (a (a (a (a Xy ai9) an6) Sj) aag) anE))
abbrev hlZ:=(q (a (a (a (a (a aaG afh) ams) Tx) Vk) aoG))
abbrev jVsQ:=(q (a (a (a (a (a (v 6) ai9) an6) Et) Dj) ae9))
abbrev hl5:=(q (a (a (a (a (a IQ afh) ams) (v 5)) DM) adG))
abbrev hl6:=(q (a (a (a (a (a (v 9) ai9) PZ) apB) Dj) (v 4)))
abbrev hl7:=(q (a (a (a (a (a Dp afh) OG) alU) DM) Ly))
abbrev cmo:=(l (o (q (a (v 8) Fd)) (q (v 8))))
abbrev cIH:=(o (q Fd) (q tX))
abbrev dcd:=(o (q (a (v 9) IQ)) (q (a (v 9) tX)))
abbrev cII:=(m (-2) akc)
abbrev hl9:=(a (a (a (m 6 Oe) bkV) cII) cnk)
abbrev d3e:=(l (q (a aEH bkF)))
abbrev cIJ:=(m 16 MB)
abbrev fb7:=(q (a OI ajI))
abbrev aih:=(v 53)
abbrev bMH:=(m (-3) Sj)
abbrev cIK:=(m (-6) akc)
abbrev fb8:=(a (a (m 7 Oe) bMH) cIK)
abbrev aWg:=(m 2 aih)
abbrev hma:=(a (a (m 12 Oe) bkV) (m (-10) akc))
abbrev hmb:=(a (a (a (m 5 Oe) aV7) (m (-4) akc)) afh)
abbrev bVF:=(m 8 KG)
abbrev b8P:=(m 4 aih)
abbrev d3f:=(m (-8) Sj)
abbrev cIL:=(m 16 KG)
abbrev bxj:=(a (v 1) GR)
abbrev bxk:=(m (-2) apR)
abbrev hme:=(q (a (a bxj an6) bxk))
abbrev bq2:=(m (-2) alU)
abbrev jVsY:=(q (a (a bxj atR) bq2))
abbrev bgn:=(m 2 apR)
abbrev bkZ:=(m 2 alU)
abbrev hmg:=(a (a (a apR (v 4)) OI) Et)
abbrev bbJ:=(m 4 KU)
abbrev d3g:=(m (-4) apR)
abbrev bxl:=(m (-4) Me)
abbrev hmh:=(o (q (a (a (a Rm afh) Xa) d3g)) (q (a (a afh Xa) bxl)))
abbrev aDq:=(m (-1) arV)
abbrev d4h:=(a (a agD (v 1)) GR)
abbrev dce:=(m 2 arV)
abbrev bbK:=(a Rm KU)
abbrev cmq:=(q bbK)
abbrev d4i:=(o aAC cmq)
abbrev ars:=(m (-1) aih)
abbrev dcf:=(a Rm aj9)
abbrev a7U:=(a Rm SG)
abbrev bEc:=(m (-8) OH)
abbrev bk0:=(m 8 OH)
abbrev d4j:=(a ahM (v 4))
abbrev d4k:=(m (-7) LH)
abbrev dcg:=(m 7 LH)
abbrev dch:=(a OH Nn)
abbrev cIM:=(o bkB aFU)
abbrev d4l:=(o (q (a (k 5) MU)) (q (a an5 Kw)))
abbrev cIN:=(q (a PZ KL))
abbrev hmi:=(o (q (a (k 5) Kp)) (q (a an5 KL)))
abbrev dci:=(o (q cnh) (q cne))
abbrev cmr:=(a (k 2) Oa)
abbrev bVG:=(a acp KU)
abbrev hmj:=(o (q (a aMA MT)) (q (a aV3 Ib)))
abbrev d4m:=(a Rc Il)
abbrev fb9:=(q (a aaS abW))
abbrev fca:=(q (a abR aaZ))
abbrev fcb:=(q (a a7y acT))
abbrev bgo:=(a (k 1) Oe)
abbrev aQF:=(m (-16) Mb)
abbrev fcc:=(q (a aKS afQ))
abbrev hmm:=(q (a aEC (m (-32) Kw)))
abbrev hmn:=(l (q (a d3Y (m 64 La))))
abbrev aQG:=(m (-4) Im)
abbrev aWh:=(m (-2) Vz)
abbrev cIO:=(a aiC Vz)
abbrev dcj:=(a (k 1) ajT)
abbrev ann:=(l (q cm8))
abbrev bMI:=(l (q af8))
abbrev dck:=(a adK aaS)
abbrev fcd:=(q (a (v 0) OI))
abbrev hmo:=(q (a (a GR aV7) (v 1)))
abbrev bVH:=(m (-4) Vz)
abbrev bxm:=(m 16 Mb)
abbrev dcl:=(a (v 7) aeA)
abbrev cIP:=(m (-6) aco)
abbrev cms:=(m 3 Vz)
abbrev a1u:=(m 8 Ii)
abbrev dcm:=(m 4 aca)
abbrev dcn:=(m 5 Vz)
abbrev hmp:=(l (q (a aEH (m 32 Kw))))
abbrev hmq:=(q (a (m (-64) La) (v 2)))
abbrev aSl:=(m 4 Im)
abbrev jVsi:=(q (a (a aaW ai8) Ly))
abbrev b8Q:=(a Rm abE)
abbrev fcf:=(q (a (a aaZ PZ) DM))
abbrev fcg:=(l (o (q (a bw4 Ib)) (q (a LQ MT))))
abbrev bxn:=(l (o aFT bVD))
abbrev fci:=(q (a bqV alG))
abbrev jVsj:=(o (q (a cHF agr)) fci)
abbrev d4n:=(a acp VZ)
abbrev d4o:=(a acs VZ)
abbrev dco:=(a (k 3) abD)
abbrev d4p:=(a (k 2) abD)
abbrev hmu:=(o (q (a (a (k 3) abW) (v 9))) (q d1s))
abbrev d4q:=(o bMn aCj)
abbrev b8R:=(a Rm OI)
abbrev fcj:=(q (a bkQ aa7))
abbrev cIQ:=(a LQ LY)
abbrev cIR:=(a LQ Kp)
abbrev cIS:=(l (q (a (v 9) acT)))
abbrev b8S:=(l (q (a aSh abO)))
abbrev d4r:=(l (q (a aEC bMA)))
abbrev aT3:=(m (-4) Kw)
abbrev aDr:=(l (q (v 9)))
abbrev cIT:=(a (v 9) Mr)
abbrev dcp:=(a afR Vz)
abbrev bVI:=(a (k 2) Xa)
abbrev fck:=(a (a Vz Vk) MQ)
abbrev fcl:=(q (a (a abE aag) (v 0)))
abbrev dcq:=(a Rm aco)
abbrev cmt:=(a (k 3) (v 5))
abbrev fcm:=(q (a (a Ni (v 9)) aeU))
abbrev bk1:=(l (q (a DM (v 1))))
abbrev a7V:=(l (q (a (v 1) Dj)))
abbrev hmw:=(q (a (a DM asn) (v 1)))
abbrev aWi:=(m 11 Dj)
abbrev d4s:=(l (q (a aEH bqT)))
abbrev bq3:=(m (-3) KU)
abbrev bxo:=(m (-10) Dj)
abbrev cIU:=(m 34 Ib)
abbrev cIV:=(m 5 OH)
abbrev bgp:=(m 3 Dj)
abbrev bMJ:=(m 16 Ib)
abbrev aT4:=(m 4 Kw)
abbrev dcr:=(a (a (k 7) Ly) (v 5))
abbrev d4t:=(o (q dbN) (q dbg))
abbrev d4u:=(a VZ aes)
abbrev dcs:=(a acp aaS)
abbrev d4v:=(a (k 3) abR)
abbrev bk2:=(m 4 Me)
abbrev dct:=(a (k 2) abR)
abbrev d4w:=(a acp Vz)
abbrev fcn:=(q (a Vz abR))
abbrev d4x:=(a (k 3) abE)
abbrev d4y:=(a abE aaS)
abbrev bk3:=(a Rm Mr)
abbrev cmu:=(q bk3)
abbrev fco:=(l (o cmu aUg))
abbrev fcp:=(q (a OH aQG))
abbrev aWj:=(m 2 abd)
abbrev d4z:=(a aca adK)
abbrev d4A:=(a aes abd)
abbrev cIW:=(a (k 2) PZ)
abbrev fbo:=(q (a (k 1) aj9))
abbrev bVJ:=(a (k 1) aco)
abbrev hmx:=(o bVE (q (a aiC aaW)))
abbrev fbp:=(q (a MQ Oe))
abbrev bMK:=(l (q acr))
abbrev fbq:=(q (a bMe Lr))
abbrev cmv:=(q anD)
abbrev hmy:=(a (a aQA (m 6 Lr)) a4m)
abbrev a7W:=(m (-2) acr)
abbrev bxp:=(m (-3) OG)
abbrev hmz:=(a (a aQB (m 7 Lr)) bxp)
abbrev cIX:=(m (-6) acr)
abbrev jVsp:=(a (a (k 41) (m 12 Lr)) a4m)
abbrev jVsq:=(a (a (k 122) (m 38 Lr)) (m (-21) OG))
abbrev dcu:=(m 5 Lr)
abbrev cmw:=(m (-4) acr)
abbrev d4B:=(m (-8) OG)
abbrev fbr:=(q (a US aSl))
abbrev dcv:=(a (k 3) Mw)
abbrev hmC:=(o (q dcv) (q (a ahM KG)))
abbrev aKX:=(m (-4) (v 5))
abbrev bqr:=(a (k 1) Kw)
abbrev cnz:=(l (q (a bqr Vk)))
abbrev bqs:=(l (q (a MU aag)))
abbrev d4C:=(o aDp (q (a (a (a OK Lr) DM) tX)))
abbrev hmD:=(b 1 cnz (b 2 bqs (l d4C)))
abbrev dcw:=(l (q (a a7J Xa)))
abbrev fbs:=(a (a Im agC) tX)
abbrev hmE:=(q (a (a (a LY ajI) (v 8)) Nj))
abbrev cIY:=(q (a Kp Im))
abbrev dcx:=(o (q (a Kp (v 8))) cIY)
abbrev dcy:=(l (q (a (a KG O3) aa7)))
abbrev dbs:=(l (q (a aQv (m (-64) Ib))))
abbrev dbt:=(l (q (a dcv aMx)))
abbrev cIZ:=(l (q (a aSc ab5)))
abbrev dbu:=(a tX Nj)
abbrev dbv:=(l (q (a (a dbu ajV) OG)))
abbrev b8T:=(a Ni Mr)
abbrev dbw:=(l (q (a b8T adr)))
abbrev cI0:=(l (q (a MU aoT)))
abbrev cnA:=(l (q (a Vk MB)))
abbrev bEd:=(l (q aYF))
abbrev cnB:=(l (q (a (a Mr aac) MQ)))
abbrev cnC:=(l (q (a (a Nn TO) (v 0))))
abbrev cI1:=(l (q (a a7z afw)))
abbrev dbx:=(l (q (a (a (a (a (a Nn NW) (v 8)) (v 2)) Gq) (v 1))))
abbrev cnD:=(q (a US KL))
abbrev cI2:=(l (q (a a7K ag2)))
abbrev d4D:=(a MU (v 8))
abbrev jVsu:=(l (o aFU (q (a d4D ajU))))
abbrev fbt:=(l (q (a (a (a agD MI) Xy) ahj)))
abbrev d4E:=(l (q (a (a (a (a (a (v 4) Nn) adP) IK) (v 8)) TY)))
abbrev dby:=(l (q (a (a (a (a (a Ly Mr) adr) (v 3)) tX) UR)))
abbrev dbz:=(l (q (a (a (a (a (a (v 7) Nn) NW) OI) (v 8)) (v 2))))
abbrev dbA:=(o ax2 (q LQ))
abbrev dbB:=(o ax2 aUg)
abbrev dcJ:=(l (q (a (a Mw LQ) aaT)))
abbrev dcK:=(l (q (a aV0 (m 64 Ib))))
abbrev dcL:=(l (q (a a1h KU)))
abbrev cnE:=(m (-6) KU)
abbrev fbu:=(a (a (a (a (a Rm aac) aH4) Gu) IK) cnE)
abbrev cnF:=(q (v 2))
abbrev cnG:=(l (o (q aV4) cnF))
abbrev fbv:=(o (q (a bU8 adb)) (q (a bbH ac2)))
abbrev d4F:=(o (q Ib) (q a1l))
abbrev hmG:=(o (q (a aJw aT4)) hmE)
abbrev fbw:=(l (o aFU (q (a (a bqV (v 8)) ajU))))
abbrev fbx:=(o (q Ly) (q bqU))
abbrev d4G:=(a acp KG)
abbrev d4H:=(o (q (a (a (k 2) Mw) aMx)) (q (a d4G a1h)))
abbrev hmH:=(a (a (a b8t MI) Xy) ahj)
abbrev fcC:=(l (o (q (a a7I Dp)) (q (a Mb (v 9)))))
abbrev bqt:=(m (-16) Ib)
abbrev bML:=(m 3 KU)
abbrev hmI:=(q (a (a daP adb) Il))
abbrev hmJ:=(q (a (a a1q ac2) GE))
abbrev hmK:=(o (q (a b8d aT4)) (q (a (a (a b8p ajI) (v 8)) Nj)))
abbrev fcD:=(q (a bD5 tX))
abbrev bVK:=(l (q (a KL LY)))
abbrev d4I:=(o (q (a bD2 (v 8))) cIY)
abbrev a7X:=(a (k 1) LH)
abbrev hlA:=(b 34 (b 33 jVsu aBA) (b 35 fbt d4E))
abbrev hlB:=(q (a (a (a (a (a acp aac) aH4) Gu) IK) cnE))
abbrev hlC:=(o (q (a bf8 Gq)) (q (a La GR)))
abbrev cI3:=(a (k 2) Kw)
abbrev cI4:=(a acp MU)
abbrev d4J:=(a bkI DM)
abbrev d4K:=(a MU Dj)
abbrev d4L:=(l (q (a Nn aah)))
abbrev fcE:=(q (a LQ Dp))
abbrev fcF:=(q (a LQ OI))
abbrev hlD:=(o (q (a O3 (v 9))) (q (a O3 Me)))
abbrev fcG:=(q (a (v 9) aa7))
abbrev cnH:=(a a4w Et)
abbrev fcH:=(q (a cnH ac2))
abbrev hlE:=(q (a (a bqZ abd) adr))
abbrev hlF:=(q (a aFV (m (-64) KG)))
abbrev hlG:=(q (a (a (a (v 9) La) aEI) acN))
abbrev cI5:=(a Dp OK)
abbrev hlH:=(q (a (a cI5 aBx) aaW))
abbrev d4M:=(a aaS SG)
abbrev d4N:=(l (q (a d4M aeW)))
abbrev d4O:=(l (q (a (a abR Rc) aeX)))
abbrev fcI:=(q (a Nn aJv))
abbrev bVL:=(l (q (a Xa Im)))
abbrev fcJ:=(q (a (a Rc Vk) MQ))
abbrev fcK:=(q (a (a SG aag) (v 0)))
abbrev bxq:=(a Gu Dj)
abbrev cI6:=(l (q (a bxq ajI)))
abbrev d4P:=(a aaS Nn)
abbrev d4Q:=(a SG MI)
abbrev hlI:=(a (a (a d4Q (v 9)) (v 3)) LH)
abbrev bbL:=(a (k 1) VZ)
abbrev bMM:=(m (-4) aaZ)
abbrev fcL:=(q (a (v 4) Im))
abbrev dcM:=(o aFP (q (a (a Nn (v 9)) TY)))
abbrev dcN:=(l (q (a (a (a afq LY) TO) ag2)))
abbrev dcO:=(l (q (a (a (a afr Im) aac) ahK)))
abbrev hlJ:=(q (a (a (a (a (a adF SG) aeW) KL) TO) ag2))
abbrev hmV:=(q (a (a (a (a (a ac6 Rc) aeX) Kp) aac) ahK))
abbrev hmW:=(q (a (a (a (a (a (v 8) SG) MI) adK) (v 9)) (v 3)))
abbrev bxr:=(l (o faC (q (v 6))))
abbrev bqu:=(l (o (q (a (v 7) IQ)) (q (v 7))))
abbrev hmX:=(q (a (a DM arS) (v 1)))
abbrev cnI:=(m 6 Im)
abbrev aMG:=(m (-4) KL)
abbrev aSm:=(m (-2) aaZ)
abbrev bVM:=(a (v 6) (v 5))
abbrev hmY:=(q (a (a bVM adb) Vz))
abbrev jVtE:=(a (a (a (v 6) acS) (v 7)) Vz)
abbrev bEe:=(a tX (v 7))
abbrev hm4:=(a (a (a (a bEe MB) adK) adP) Vz)
abbrev a4z:=(m (-3) KL)
abbrev dcP:=(a (m 7 Im) a4z)
abbrev dcQ:=(m (-6) aaZ)
abbrev dcR:=(m 12 Im)
abbrev dcS:=(m 38 Im)
abbrev dcT:=(m (-21) KL)
abbrev bEf:=(m (-31) (v 3))
abbrev bk4:=(m 5 Im)
abbrev b8U:=(m 3 Rc)
abbrev dcU:=(m 21 Im)
abbrev bEg:=(m (-8) KL)
abbrev bMN:=(m (-12) (v 3))
abbrev hm5:=(l (q (a aKW (m 64 KG))))
abbrev bVN:=(m (-7) Dj)
abbrev cnJ:=(m (-3) Rc)
abbrev cnK:=(m (-13) (v 1))
abbrev aJr:=(m 8 (v 3))
abbrev hm6:=(q (a (a aUb adK) NW))
abbrev hm7:=(q (a (a MI abd) Mb))
abbrev hm8:=(o (q (a a4i DM)) (q (a MB Dj)))
abbrev d4R:=(a acs Nw)
abbrev bMO:=(a Rm (v 3))
abbrev bgq:=(m (-3) (v 4))
abbrev a4A:=(m 3 (v 4))
abbrev cI7:=(a Rm aaS)
abbrev d4S:=(o bU7 axY)
abbrev dcV:=(a Rm aa7)
abbrev dcW:=(m 3 aaZ)
abbrev a4B:=(a (k 1) (v 9))
abbrev d4T:=(a abD aca)
abbrev hm9:=(a (a aaW afR) (m 4 akb))
abbrev dcX:=(m (-4) akb)
abbrev jVtL:=(q (a (a acN aco) dcX))
abbrev fcM:=(l (o jVCj b8g))
abbrev bqv:=(a Rm Ri)
abbrev cI8:=(a (k 1) adK)
abbrev dcY:=(l (q (a (v 9) acS)))
abbrev dcZ:=(l (q (a aSh ab5)))
abbrev d4U:=(l (q (a a4w afQ)))
abbrev hnf:=(a (a (a adK Kp) (v 9)) (v 3))
abbrev cnL:=(q ai8)
abbrev bgr:=(l (o (q IQ) (q Fd)))
abbrev bqw:=(l (o (q (a (v 5) tX)) (q (a (v 5) Fd))))
abbrev d4V:=(o (q (a (v 8) Et)) (q (a (v 8) Fd)))
abbrev bbM:=(l (o (q (a (v 7) Et)) (q (a (v 7) tX))))
abbrev dc1:=(a PZ (v 9))
abbrev d4W:=(a bVM adV)
abbrev hnh:=(a (a (a bEe KL) ai8) aeW)
abbrev bk5:=(a (v 1) DM)
abbrev cnM:=(m (-2) akb)
abbrev bk6:=(m (-2) af8)
abbrev bEh:=(m 2 akb)
abbrev fcN:=(l (o (q aUb) awd))
abbrev cI9:=(l (q (a cnH abO)))
abbrev jVVS:=(l (q (a (v 6) adb)))
abbrev cnN:=(l (q (a a4w ac2)))
abbrev cJa:=(a Dp MU)
abbrev hni:=(q (a (a aaZ Tx) aeA))
abbrev cJb:=(a abW Sj)
abbrev aId:=(m 2 aaZ)
abbrev d4X:=(a Kp aId)
abbrev dc3:=(l (q (a (k 1) abE)))
abbrev b8V:=(l (q (a bxq aeX)))
abbrev hnj:=(q (a (a aaZ Kp) GR))
abbrev dc4:=(a SG LQ)
abbrev cnO:=(a abD Oe)
abbrev cJc:=(l (q (a (v 0) US)))
abbrev bVO:=(l (q (a MQ OH)))
abbrev fcO:=(o axY (q (a (a a7C (v 9)) TY)))
abbrev hnk:=(a (a (a ahM afq) OK) TO)
abbrev hnl:=(q (a (a DM aoF) (v 1)))
abbrev cJd:=(a bVM acT)
abbrev dc5:=(a (a (v 6) adb) (v 7))
abbrev bqx:=(m (-4) VZ)
abbrev bgs:=(m (-3) Im)
abbrev d4Y:=(m (-6) VZ)
abbrev dc6:=(m 3 Sj)
abbrev dc7:=(m 64 Mb)
abbrev d4Z:=(a acp aaZ)
abbrev fcP:=(l (o aEA b8O))
abbrev d40:=(l (q (a cnH ab5)))
abbrev d41:=(a (v 6) adP)
abbrev dc8:=(l (q d41))
abbrev d42:=(l (q (a a4w adr)))
abbrev dc9:=(a (k 2) US)
abbrev cJe:=(a (v 2) DM)
abbrev d43:=(l (q (a (v 0) PZ)))
abbrev fcQ:=(q (a MQ OG))
abbrev b8W:=(a (k 3) (v 4))
abbrev dda:=(a Oa (v 9))
abbrev hnm:=(q (a (a (a afq Nn) TO) ag2))
abbrev d44:=(a afr Mr)
abbrev jVtT:=(q (a (a d44 aac) ahK))
abbrev d45:=(a bVM acS)
abbrev hnp:=(a (a (a bEe La) ajT) adV)
abbrev bVP:=(m (-3) OH)
abbrev hnq:=(a (a aQB (m 7 Mr)) bVP)
abbrev jVtW:=(a (a (k 130) (m 38 Mr)) (m (-21) OH))
abbrev hns:=(a (a aMA (m 5 Mr)) arS)
abbrev hnv:=(a (a (k 20) (m 5 Mr)) bVP)
abbrev hnw:=(a (a (k 70) (m 21 Mr)) bEc)
abbrev d46:=(m (-14) Ib)
abbrev bk7:=(a acs (v 9))
abbrev cnP:=(k (-64))
abbrev hnx:=(o (q (a Dp abO)) (q (a aQw acT)))
abbrev b8X:=(l (q (a a7R aa7)))
abbrev hny:=(q (a (a OG abR) Mr))
abbrev jVtc:=(q (a (a acp LQ) a4s))
abbrev d37:=(a acs LQ)
abbrev ddb:=(a (k 3) O3)
abbrev d38:=(a (k 2) O3)
abbrev cJf:=(a (k 3) Ri)
abbrev fcR:=(q (a Ri LQ))
abbrev d39:=(a KU MU)
abbrev fcS:=(o aV8 (q cJb))
abbrev fcT:=(q (a b8W Im))
abbrev hnB:=(a (a aQB (m 7 Im)) a4z)
abbrev d4a:=(o (q (a acs LY)) (q aWb))
abbrev bVQ:=(l (o (q Mo) (q cIm)))
abbrev cJg:=(o (q bqZ) (q bU2))
abbrev d4b:=(b 1 fa1 daK)
abbrev hnC:=(o awc (q (a cHY O3)))
abbrev hnD:=(a (a (a OH O3) Gq) (v 9))
abbrev hnE:=(a (a (a US LQ) GR) Dp)
abbrev cnQ:=(l (q (a a7K acS)))
abbrev hnF:=(b 11 (l (q (a Ni LH))) (l (q (a Ni MB))))
abbrev fcU:=(l (q (a aFV (m (-16) KG))))
abbrev fcV:=(l (q (a cng aFN)))
abbrev hnG:=(b 14 (b 13 (l (o (q (a Lr Nj)) (q (a Lr MI)))) fcU) (b 15 (l (q (a (a MB SG) aa7))) fcV))
abbrev ddc:=(l (q (a (v 9) adb)))
abbrev cJh:=(l (q (a aSh ac2)))
abbrev hnH:=(b 22 (b 21 (l (q (a (a cJa ams) Oe))) (l (q (a (a LQ PZ) aeA)))) (b 23 (l (q (a (a O3 OG) afQ))) apQ))
abbrev hnI:=(b 29 ann (l (q (a (a PZ aag) (v 0)))))
abbrev ddd:=(l (q (a (a (a afq OK) TO) ag2)))
abbrev d4c:=(a (v 8) PZ)
abbrev hnK:=(b 36 (b 34 (b 33 (l (q (a (a (a (a (a PZ Nj) (v 9)) (v 3)) Ii) (v 2)))) amG) (b 35 (l (o axY (q (a (a Kp (v 9)) TY)))) aEF)) (b 38 (b 37 ddd (l (q (a (a (a (a (a (v 5) PZ) aeA) Ly) (v 9)) aeU)))) (b 39 (l (q (a (a (a (a (a Et OG) afQ) (v 4)) Dp) abS))) (l (q (a (a (a (a d4c Nj) Tx) (v 9)) (v 3)))))))
abbrev hnL:=(b 42 (b 41 bqu bgr) (b 43 bqw bbM))
abbrev hnM:=(b 45 (l (o aFP (q Rc))) fa5)
abbrev fcW:=(q (a (a (a Nj (v 3)) Mb) (v 1)))
abbrev hnN:=(q (a (a DM aqA) (v 1)))
abbrev d4d:=(l (q (a aKW cIL)))
abbrev hnO:=(q (a (a MI Rc) aaT))
abbrev fcX:=(a (a (a a7B Vk) adb) aoS)
abbrev bMP:=(m (-3) Me)
abbrev d4e:=(a KU NW)
abbrev hnP:=(o (q (a bkL DM)) (q (a LH Dj)))
abbrev d4f:=(o (q (a Mw Ib)) (q (a bbE MT)))
abbrev d4g:=(a Dp Mw)
abbrev hnQ:=(q (a (a bU2 acT) Il))
abbrev hnR:=(q (a (a bqZ abO) GE))
abbrev hnS:=(o awc (q (a cHY Ri)))
abbrev hnT:=(a (a (a OH Ri) Gq) (v 9))
abbrev hnU:=(a (a (a US Oe) GR) Dp)
abbrev dde:=(l (q (a US ab5)))
abbrev hnV:=(q (a (a d1i GR) MU))
abbrev d5h:=(a OG Nj)
abbrev ddf:=(a OG MI)
abbrev hnW:=(q (a (a MB abD) aa7))
abbrev hnX:=(q (a (a cJa aoU) Sj))
abbrev hnY:=(q (a (a Oe OI) aeA))
abbrev hmL:=(q (a (a Ri Me) afQ))
abbrev bEi:=(l (q cmn))
abbrev hmM:=(q (a (a OI aag) (v 0)))
abbrev hmN:=(o (q (a (a Oe Kp) GR)) (q (a (a (a Oe Kp) Dp) abS)))
abbrev hmO:=(q (a (a (a (a (a OI Nj) (v 9)) (v 3)) Ii) (v 2)))
abbrev d5i:=(l (q (a MQ KU)))
abbrev hmP:=(q (a (a (a (a (a (v 5) OI) aeA) Ly) (v 9)) aeU))
abbrev hmQ:=(q (a (a (a (a (a Et Me) afQ) (v 4)) Dp) abS))
abbrev jVt6:=(a (a (a (a (v 8) OI) Nj) SG) (v 9))
abbrev fcY:=(a (a DM an6) (v 1))
abbrev hmS:=(q (a (a MI VZ) aaT))
abbrev hmT:=(o (q (a MI GE)) (q (a aUb Il)))
abbrev fcZ:=(l (o (q (a bU8 acT)) (q (a bbH abO))))
abbrev fc0:=(b 1 daK aq2)
abbrev d5j:=(a Rm acS)
abbrev d5k:=(l (q (a LY aah)))
abbrev d5l:=(a Kp ai6)
abbrev d5m:=(a Dp MI)
abbrev ddg:=(l (q (a d1M KL)))
abbrev fc1:=(q (a bxq afQ))
abbrev hmU:=(a (a (a afq MU) TO) ag2)
abbrev d5n:=(o aCj b8O)
abbrev cnR:=(q bqr)
abbrev d5o:=(l (q (a bVI La)))
abbrev d5p:=(l (q (a b8p Mr)))
abbrev d5q:=(a Lr aiC)
abbrev hod:=(a (a (a Rc ajz) Dp) La)
abbrev hoe:=(a (a (a SG ajV) (v 9)) OK)
abbrev d5r:=(l (q (a VZ SG)))
abbrev fc2:=(q (a abD Rc))
abbrev hof:=(o (q (a abD (v 9))) fc2)
abbrev hog:=(q (a (a abW MU) Ly))
abbrev d5s:=(m (-4) af8)
abbrev cJi:=(l (q (a aFV bMA)))
abbrev fc4:=(q (a Oe O3))
abbrev hoh:=(a (a (a abE MI) (v 9)) (v 3))
abbrev cJj:=(l (q (a aKW bqT)))
abbrev d5t:=(a Kp abE)
abbrev ddh:=(m (-10) Ib)
abbrev ddi:=(m (-4) aca)
abbrev d5u:=(a Mb Nw)
abbrev bgt:=(m 3 Im)
abbrev ddj:=(a (k 4) (v 9))
abbrev cJk:=(a acp Dp)
abbrev fc5:=(q (a Xa Kw))
abbrev hoi:=(a (a (a SG Mw) (v 9)) (v 3))
abbrev ddk:=(m 6 Kw)
abbrev bEj:=(m (-8) La)
abbrev cJl:=(a (k 1) aag)
abbrev cJm:=(m (-4) aaW)
abbrev bgu:=(l (o bVg (q Il)))
abbrev hoj:=(b 1 (l (q (a a7R Xa))) (b 2 d4L ape))
abbrev fc6:=(l (o aFT cmq))
abbrev d5v:=(l (q (a aUd aa7)))
abbrev ddl:=(l (q (a (v 0) Oa)))
abbrev cJn:=(m 3 aaW)
abbrev fc7:=(q (a (v 6) adV))
abbrev d5w:=(a (k 1) abW)
abbrev d5x:=(l (q arV))
abbrev d5y:=(a Rm af8)
abbrev hol:=(q (a (a bVs (v 9)) aeU))
abbrev hon:=(a (a (a aiC OK) (v 9)) (v 3))
abbrev ddm:=(m 3 acr)
abbrev cJo:=(a (k 1) acr)
abbrev b8Y:=(m 3 OH)
abbrev d5z:=(o (q Dj) (q aQC))
abbrev hoo:=(a (a (a acN MI) (v 9)) (v 3))
abbrev ddn:=(a (k 3) Mr)
abbrev d5A:=(a ahM Nn)
abbrev d5B:=(m (-5) Ii)
abbrev bbN:=(m 3 (v 9))
abbrev d5C:=(m (-3) acr)
abbrev aWk:=(m (-3) (v 9))
abbrev d5D:=(a (k 3) LH)
abbrev d5E:=(a ahM Nj)
abbrev d5F:=(a La agC)
abbrev ddo:=(a OK ajI)
abbrev d5G:=(l (q (a aWb acT)))
abbrev bMQ:=(m (-8) Ii)
abbrev fc8:=(q (a aFV bMQ))
abbrev fc9:=(q (a a1q aah))
abbrev b8Z:=(l (q (a MI La)))
abbrev d5H:=(a US TO)
abbrev cJp:=(l (q (a (a (v 2) Dp) adV)))
abbrev cJq:=(l (q (a d3H afw)))
abbrev hop:=(o aFU (q (a d4D TY)))
abbrev fda:=(a (a (a NW (v 3)) Hk) (v 1))
abbrev fdb:=(q (a aKW a1u))
abbrev fdc:=(q (a Xa KU))
abbrev fdd:=(a (a (a aUb aac) aa7) aoS)
abbrev ddp:=(o (q (a tX aaT)) (q (a aBz aa7)))
abbrev jVjl:=(l (o (q (a Mw aah)) (q (a bbE Xa))))
abbrev bbO:=(l (o (q IK) (q bMO)))
abbrev d5I:=(o (q daV) (q daW))
abbrev cnS:=(l (o (q (a (k 3) Gu)) (q (a ahM (v 2)))))
abbrev b80:=(a (k 1) Mb)
abbrev d5J:=(o (q (a acs NW)) (q b80))
abbrev d5K:=(a acp NW)
abbrev d5L:=(a (k 2) Mb)
abbrev ddq:=(o (q (a (k 2) Dp)) (q (a acp (v 9))))
abbrev d5M:=(a (v 1) (v 9))
abbrev bk8:=(l (o (q Gu) (q bf9)))
abbrev ddr:=(o (q cH4) (q d2N))
abbrev hos:=(o (q (a an5 Mo)) (q (a (k 5) (v 1))))
abbrev hou:=(l (o aDp (q (a ddo OI))))
abbrev how:=(b 2 (b 1 avC (l (q (a d5F Me)))) (b 3 hou (b 4 cnz bqs)))
abbrev hoz:=(a (a (a Im OI) Dj) (v 8))
abbrev fdf:=(o aEA (q (a (a (a LY Me) DM) tX)))
abbrev d5N:=(o aFU bMr)
abbrev d5O:=(o bDT awc)
abbrev hoA:=(q (a (a d2q Dj) LH))
abbrev hoB:=(q (a (a d2r DM) Nj))
abbrev hoC:=(o (q d4e) (q (a KU Mw)))
abbrev hoE:=(q (a (a (a (v 8) LH) aqA) O3))
abbrev hoF:=(q (a (a dbu aoT) LQ))
abbrev fdg:=(q (a MU aoU))
abbrev cnT:=(a (k 1) O3)
abbrev bMR:=(l (q cnT))
abbrev hoH:=(o (q (a (a Me MU) DM)) (q (a (a (a Me MU) tX) abS)))
abbrev hoI:=(q (a (a (a (a (a Ni NW) (v 8)) (v 3)) Ib) (v 2)))
abbrev dds:=(l (q (a (v 0) Nn)))
abbrev d5P:=(l (q (a MQ Mr)))
abbrev d5Q:=(o aFU (q (a (a bqV (v 8)) TY)))
abbrev hoJ:=(a (a (a (a afq Ni) adP) MB) Xy)
abbrev hoK:=(a (a (a (a afr Lr) adr) MI) aaG)
abbrev hoL:=(q (a (a (a (a (a (v 5) Ni) adP) Ly) (v 8)) aeU))
abbrev hoM:=(q (a (a (a (a (a Et Lr) adr) (v 4)) tX) abS))
abbrev hoN:=(a (a (a d2A NW) Ri) (v 8))
abbrev hoO:=(q (a (a Dp aoF) (v 1)))
abbrev fdh:=(q (a Xa OG))
abbrev hoP:=(o (q (a acs Oa)) (q a1o))
abbrev d5R:=(o (q (a acp Mo)) (q (a (k 2) (v 1))))
abbrev hoQ:=(o (q (a ahM NW)) (q (a (k 3) Mb)))
abbrev hoR:=(o (q (a (k 5) DM)) (q (a an5 Dj)))
abbrev hoS:=(o (q (a a7A aag)) (q (a Kw Vk)))
abbrev d5S:=(a (v 9) Mb)
abbrev d5T:=(a (k 4) DM)
abbrev d5U:=(a aka Dj)
abbrev hoT:=(o aFT (q (a (a MU aeX) US)))
abbrev cIr:=(l (q (a bqH Vk)))
abbrev ddt:=(l (q (a MI aag)))
abbrev hoU:=(a (a (a La US) Dj) (v 8))
abbrev hoV:=(a (a (a OK OH) DM) tX)
abbrev fdi:=(q (a a7J acT))
abbrev hoW:=(o (q (a Im Nm)) (q (a Im NW)))
abbrev bk9:=(a (k 1) KG)
abbrev b82:=(l (q bk9))
abbrev d5V:=(a tX Mw)
abbrev hoX:=(q (a (a d5V ahL) KU))
abbrev hoY:=(q (a (a OH Kp) acS))
abbrev hoZ:=(q (a (a US KL) ab5))
abbrev d5W:=(l (q (a dbf Kw)))
abbrev fdj:=(q (a (a Kp TO) (v 0)))
abbrev d5X:=(l (q (a (a (v 2) Dp) adP)))
abbrev d5Y:=(l (q (a d3H adr)))
abbrev ho1:=(q (a (a OH MI) DM))
abbrev ho3:=(a (a (a bMs MI) tX) abS)
abbrev d5Z:=(a Kp Nm)
abbrev ho4:=(a (a (a d5Z (v 8)) (v 3)) Ib)
abbrev d50:=(a MI (v 8))
abbrev d51:=(o aMy (q (a d50 TY)))
abbrev ho5:=(q (a (a (a (a (a afq Kp) acS) LH) Xy) ag2))
abbrev ho6:=(q (a (a (a (a (a afr KL) ab5) Nj) aaG) ahK))
abbrev ho7:=(q (a (a (a (a (a (v 5) Kp) acS) Ly) (v 8)) aeU))
abbrev ho8:=(q (a (a (a (a (a Et KL) ab5) (v 4)) tX) abS))
abbrev ho9:=(q (a (a (a (a (a (v 7) Kp) Nm) Ni) (v 8)) (v 3)))
abbrev hpc:=(q (a (a Dp af7) (v 1)))
abbrev ddu:=(l (q (a Xa Mr)))
abbrev bMS:=(m (-3) Mr)
abbrev jVuw:=(a (a (a (a (a ahM LH) aac) aa7) aoS) bMS)
abbrev fdk:=(l (o (q (a (k 7) IK)) (q (a amf (v 3)))))
abbrev fdl:=(o (q (a acp Nm)) (q (a (k 2) Ii)))
abbrev hpf:=(o (q (a (k 7) Gu)) (q (a amf (v 2))))
abbrev hph:=(o (q (a NW aah)) (q (a a7M Xa)))
abbrev b83:=(l (o (q bkA) (q KL)))
abbrev d52:=(o (q aSc) (q bqR))
abbrev d53:=(a Kw aeW)
abbrev d54:=(a (v 8) KG)
abbrev hpi:=(o (q (a ahM Mo)) (q (a (k 3) (v 1))))
abbrev d55:=(a ahM LY)
abbrev d56:=(a (k 3) Im)
abbrev cnU:=(l (q (a LY aag)))
abbrev d47:=(o jVCj (q (a d5l O3)))
abbrev ddv:=(l (q (a (a (a Mr O3) Dj) (v 8))))
abbrev ddw:=(o awc (q (a (a (a Nn LQ) DM) tX)))
abbrev fdm:=(a (a (a US ai6) (v 8)) MI)
abbrev jVju:=(q (a KU tX))
abbrev fdo:=(q (a Oa OH))
abbrev cIs:=(o (q (a Oa (v 8))) fdo)
abbrev b84:=(l (q (a aQv bqQ)))
abbrev ddx:=(l (q (a a1r ac2)))
abbrev ddy:=(l (q (a (a bbB Ly) ab5)))
abbrev ddz:=(l (q (a bbB adr)))
abbrev dcz:=(l (q (a (a a1q Rc) aah)))
abbrev dcA:=(l (q (a (a b8j aoT) Sj)))
abbrev dcB:=(l (q (a (a LQ Ni) adV)))
abbrev dcC:=(a O3 Lr)
abbrev dcD:=(l (q (a dcC afw)))
abbrev dcE:=(l (q (a LY am6)))
abbrev bEk:=(l (q (a Vk Kw)))
abbrev cnV:=(q (a OK KL))
abbrev blb:=(l (q (a a7z afQ)))
abbrev hnZ:=(a (a (a Ni Mw) (v 8)) (v 2))
abbrev dcF:=(l (q (a (a hnZ GE) (v 1))))
abbrev dcG:=(l (q d3G))
abbrev b85:=(l (q (a bgc ag2)))
abbrev jVu1:=(a (a (a agD MU) Xy) ahj)
abbrev bqy:=(l (q jVu1))
abbrev b86:=(l (q (a (a (a afg Kw) aaG) anC)))
abbrev dcH:=(l (q (a (a (a (a (a afq Ni) adV) La) Xy) ahj)))
abbrev dcI:=(l (q (a (a (a (a (a afr Lr) afw) OK) aaG) anC)))
abbrev b87:=(l (q (a (a (a (a (a (v 4) Ni) adV) IK) (v 8)) TY)))
abbrev b88:=(l (q (a (a (a (a (a Ly Lr) afw) (v 3)) tX) UR)))
abbrev ddK:=(l (q (a (a (a (a d2A Mw) SG) (v 8)) (v 2))))
abbrev b89:=(l (q (a aV0 aSi)))
abbrev ddL:=(l (q (a adb Me)))
abbrev cnW:=(a (v 5) (v 4))
abbrev ddM:=(l (q (a (a cnW acS) Oe)))
abbrev d48:=(a (a Fd (v 6)) KG)
abbrev ddN:=(o (q (a (a (a (v 5) adP) (v 6)) Oe)) (q (a (a (a d48 SG) Xa) Oe)))
abbrev fdp:=(q (a (a (a (a a7A La) (v 2)) Ri) atR))
abbrev d49:=(q (a Mr Il))
abbrev d5a:=(o (q (a a1i GE)) d49)
abbrev hn5:=(o (q (a bgh LY)) (q (a (v 3) Im)))
abbrev d5b:=(a Mr DM)
abbrev d5c:=(b 1 cnU apQ)
abbrev hn6:=(b 2 d5c (b 3 (l d47) aq2))
abbrev d5d:=(l (q (a a7K aQG)))
abbrev d5e:=(o (q (a bbD aSl)) (q fdm))
abbrev cIt:=(l (q (a KU US)))
abbrev d5f:=(l (q (a (v 5) adP)))
abbrev d5g:=(a Rm af7)
abbrev fdq:=(a (a (a OH af7) tX) MB)
abbrev ddO:=(a acs (v 5))
abbrev d6h:=(a KL af7)
abbrev d6i:=(a acp OH)
abbrev hn7:=(a (a (a acs OH) af7) tX)
abbrev ddP:=(a (k 3) US)
abbrev hn8:=(o (q (a ddP aSl)) (q (a (a (a dc9 ai6) (v 8)) MI)))
abbrev hn9:=(o (q (a bVz (v 8))) fdo)
abbrev cnX:=(l (q (a bqP Kw)))
abbrev hoa:=(q (a (a (a (a (a ahM MU) La) (v 2)) Ri) atR))
abbrev d6j:=(o (q (v 9)) (q aIb))
abbrev ddQ:=(a LQ DM)
abbrev d6k:=(a acp (v 5))
abbrev cIu:=(a (k 2) Et)
abbrev hob:=(o (q (a (a aYE Ri) Mb)) (q (a (a (v 5) Oe) NW)))
abbrev d6l:=(a Rm acT)
abbrev ddR:=(a acs tX)
abbrev fdr:=(q (a bqr aa7))
abbrev fds:=(q (a La aUc))
abbrev fcq:=(q (a OK aMC))
abbrev bVR:=(l (q (a Im OK)))
abbrev ddS:=(q (a LY La))
abbrev awe:=(l (q Ii))
abbrev d6m:=(a US Im)
abbrev cIv:=(a Oa KL)
abbrev cIw:=(m 3 (v 8))
abbrev bqz:=(m (-4) (v 7))
abbrev aso:=(m (-3) (v 7))
abbrev hoc:=(a (a (a au5 adV) Oa) aso)
abbrev bqA:=(m 8 Gq)
abbrev bbP:=(m (-3) (v 8))
abbrev cIx:=(m 10 Gq)
abbrev cnY:=(m 8 Mr)
abbrev cnZ:=(m (-8) Mb)
abbrev bEl:=(m 3 Mr)
abbrev bEm:=(m (-8) Gq)
abbrev fcs:=(l (o (q (a (k 7) MU)) (q (a amf Kw))))
abbrev d6n:=(o (q (a (k 4) Mo)) (q (a aka (v 1))))
abbrev d6o:=(a Kw adP)
abbrev d6p:=(a MU adr)
abbrev fcu:=(q (a La MU))
abbrev fcv:=(q (a bbB TO))
abbrev fcw:=(q (a Nm KG))
abbrev aQH:=(l (q Gq))
abbrev jVPb:=(q (a Gq Il))
abbrev d6q:=(l (q (a GR GE)))
abbrev ddT:=(m 3 (v 6))
abbrev hpz:=(a (a (a aMx acS) US) aSk)
abbrev blc:=(m 8 (v 9))
abbrev bq4:=(m (-3) (v 6))
abbrev bq5:=(m 10 (v 9))
abbrev ddU:=(m 17 Hk)
abbrev d6r:=(m (-16) OH)
abbrev cIy:=(m 12 (v 9))
abbrev a7Y:=(m (-4) (v 6))
abbrev b9a:=(m (-8) (v 9))
abbrev fcx:=(o (q Fd) (q aV6))
abbrev bgv:=(l (o (q tX) (q aBz)))
abbrev hpA:=(o (q (a (k 8) MI)) (q (a avA MB)))
abbrev hpE:=(q (a (a MU Oa) Gu))
abbrev fcy:=(q (a bxh adF))
abbrev fcz:=(q (a afr GE))
abbrev hpG:=(q (a (a Mo (v 5)) aag))
abbrev fcA:=(q (a Dp Dj))
abbrev ddV:=(m 10 (v 7))
abbrev fcB:=(l (o ax2 (q (a d3k US))))
abbrev hpH:=(a (a (a Nj OH) tX) IQ)
abbrev fdF:=(q (a a7X Vk))
abbrev hpI:=(o (q (a (a OK KL) a4m)) (q (a (a OK MQ) ahK)))
abbrev fdG:=(q (a a4w TO))
abbrev aT5:=(l (q (v 6)))
abbrev hpJ:=(a (a (a (v 6) Ib) af7) Oa)
abbrev hpK:=(q (a (a (a IQ MT) ai6) KU))
abbrev hpL:=(q (a (a OH LY) Xa))
abbrev fdH:=(q (a d6m aah))
abbrev hpM:=(q (a (a Im ac6) MQ))
abbrev hpN:=(q (a (a LY adF) (v 0)))
abbrev fdI:=(q (a (a Mo (v 7)) aaT))
abbrev hpO:=(q (a (a (a (a (a LY GR) (v 6)) (v 2)) Dj) (v 1)))
abbrev hpR:=(o awc (q (a a4s La)))
abbrev bq6:=(a (k 3) (v 3))
abbrev fdJ:=(q (a (a (a ae9 Nw) afq) ahj))
abbrev hpS:=(a (a (a (a agD LY) Xa) Ii) afq)
abbrev d6s:=(m (-5) Im)
abbrev hpT:=(o (q (a IQ TO)) (q (a aWc aac)))
abbrev d6t:=(a Nn Dj)
abbrev b9b:=(l (q (a Lr Oa)))
abbrev cIz:=(q (a Ni KU))
abbrev d6u:=(l (q (a a7y ag2)))
abbrev ddW:=(a Ri OG)
abbrev ddX:=(a acp Nj)
abbrev hpU:=(a (a (a (k 9) aMC) aeW) Ri)
abbrev cn1:=(m 10 Ib)
abbrev ddY:=(m 6 Ib)
abbrev bVS:=(m 3 Me)
abbrev cn2:=(m 3 (v 7))
abbrev ddZ:=(a (k 2) OI)
abbrev cIA:=(a acp Me)
abbrev bEn:=(m (-3) Gq)
abbrev dd1:=(m 3 GE)
abbrev dd3:=(m (-3) GE)
abbrev cn3:=(m (-3) VZ)
abbrev dd4:=(m 3 VZ)
abbrev d6v:=(a Rm ajI)
abbrev bxs:=(m (-4) Oe)
abbrev bxt:=(m 4 Oe)
abbrev d6w:=(l (q (a aEC axg)))
abbrev cn4:=(a (a aJu Ly) (v 5))
abbrev fdK:=(q (a cn4 cIJ))
abbrev d6x:=(a (a bkJ (v 4)) Et)
abbrev fdL:=(a (a bD6 Ly) (v 5))
abbrev fdM:=(q (a afR GE))
abbrev fdN:=(q (a aco Il))
abbrev cJB:=(a Rm aiC)
abbrev bq7:=(m 2 aCm)
abbrev bEo:=(m (-2) aCm)
abbrev cn5:=(m (-2) alT)
abbrev bxu:=(m 2 alT)
abbrev cJC:=(m 2 akc)
abbrev d6y:=(a O3 Sj)
abbrev d6z:=(l (q aih))
abbrev dd5:=(a akc Ri)
abbrev hpV:=(a (a (a anm Oa) Dj) (v 4))
abbrev fdO:=(q (a arW af8))
abbrev dd6:=(m (-4) alV)
abbrev cn6:=(m (-2) alV)
abbrev fdP:=(q (a aEH ayQ))
abbrev fdQ:=(q (a bEb (v 2)))
abbrev cn7:=(m 14 Gq)
abbrev b9c:=(m 12 (v 1))
abbrev a4C:=(m 6 Gq)
abbrev aSn:=(m 8 (v 1))
abbrev b9d:=(m (-6) (v 4))
abbrev hpW:=(a (a (a KU alU) Ni) aT2)
abbrev hpX:=(a (a (a Lr aCm) Oa) apB)
abbrev fdR:=(a (a (a alU (v 4)) Ni) Et)
abbrev dd7:=(m 4 aCm)
abbrev d6A:=(a Oa aCm)
abbrev d6B:=(a (a ae9 (v 1)) GR)
abbrev b9e:=(m (-15) (v 1))
abbrev fdS:=(o (q d3o) (q (a ahM Kw)))
abbrev fdT:=(l (o awc cmu))
abbrev jVvT:=(a (a (a Fd IQ) Ly) (v 5))
abbrev hpZ:=(a (a (a aV6 (v 6)) (v 4)) Et)
abbrev fdU:=(o (q bkG) (q bDV))
abbrev cJD:=(o (q (a (k 2) Mw)) (q d4G))
abbrev fdV:=(o (q (a (k 4) Il)) (q (a aka GE)))
abbrev aCn:=(v 57)
abbrev aKY:=(m (-1) aCn)
abbrev bVT:=(q aes)
abbrev b9f:=(m 4 VZ)
abbrev cJE:=(m (-1) (v 61))
abbrev d6C:=(l (q (a bw8 adb)))
abbrev d6D:=(a (v 7) af4)
abbrev b9g:=(m (-1) (v 60))
abbrev cn8:=(a acp DM)
abbrev cJF:=(m 2 (v 60))
abbrev dd8:=(m (-2) (v 60))
abbrev d6E:=(a Dj Oe)
abbrev bVU:=(m (-2) aih)
abbrev aDs:=(v 59)
abbrev a4D:=(m (-1) aDs)
abbrev cn9:=(m 2 aCn)
abbrev d6F:=(l (q (a aa7 Sj)))
abbrev d6G:=(a aCn abD)
abbrev hp6:=(a (a (a ars OI) Dj) (v 4))
abbrev d6H:=(m (-4) aih)
abbrev ayU:=(v 58)
abbrev jVvW:=(a (a (a cIC Me) b9g) ajz)
abbrev hp8:=(a (a (a IQ (v 8)) (v 4)) Et)
abbrev hqc:=(a (a (m 7 Sj) cnJ) (m (-6) apR))
abbrev bxv:=(m 2 ayU)
abbrev d6I:=(m (-2) (v 61))
abbrev dd9:=(m 2 (v 61))
abbrev fdW:=(a (a (a (v 61) (v 4)) O3) Et)
abbrev d6J:=(a SG ars)
abbrev d6K:=(o (q bbD) (q OH))
abbrev dea:=(a Rm aes)
abbrev fdX:=(o (q bgk) (q cIB))
abbrev fdY:=(q (a af8 aj9))
abbrev fdZ:=(q (a ai8 ajk))
abbrev d6L:=(a Rm af6)
abbrev fd1:=(q (a aa7 Oe))
abbrev hqd:=(o (q aqB) (q (a aqB akb)))
abbrev cJG:=(a d3y Et)
abbrev cJH:=(a bxh (v 5))
abbrev b9h:=(m (-3) Dj)
abbrev d6M:=(a Nn aaZ)
abbrev d6N:=(a (k 3) OI)
abbrev fd2:=(q (a d6N aSl))
abbrev fd3:=(q (a Dp (v 1)))
abbrev d6O:=(a bf0 adV)
abbrev d6P:=(a bf0 aeA)
abbrev fd4:=(q (a abD OH))
abbrev bEp:=(m (-16) Gq)
abbrev hqe:=(o (q (a (a (k 3) abW) (v 8))) (q d1s))
abbrev fd5:=(q (a aEC bqQ))
abbrev bEq:=(m (-16) Hk)
abbrev fd6:=(q (a a7C La))
abbrev fd7:=(q (a aEH aSi))
abbrev bMT:=(m (-16) GE)
abbrev bEr:=(l (o b8n bD1))
abbrev aG2:=(m 4 (v 0))
abbrev art:=(m 32 (v 3))
abbrev coa:=(a (a (a (a (a (a bxh aG2) Xy) cn2) art) aac) Gu)
abbrev fd8:=(q (a (a coa acS) aag))
abbrev aaX:=(m (-2) (v 0))
abbrev aOv:=(m (-16) (v 3))
abbrev deb:=(a (a (a (a (v 4) aaX) tX) ac6) aOv)
abbrev fd9:=(q (a deb Xa))
abbrev aaw:=(m 2 (v 0))
abbrev jVWa:=(a (a (a bxh aaw) (v 8)) adF)
abbrev aMH:=(m 16 (v 3))
abbrev cJI:=(l (q (a (a jVWa aMH) aah)))
abbrev d6Q:=(a aMB Mr)
abbrev dee:=(a (a (k 1) aaw) (v 8))
abbrev fea:=(q (a dee acT))
abbrev bld:=(a aaX tX)
abbrev feb:=(q (a bld abO))
abbrev cJJ:=(a aaw (v 8))
abbrev at1:=(l (q cJJ))
abbrev bq8:=(a ap5 TY)
abbrev cob:=(l (q (a (a (a bq8 KL) aaX) tX)))
abbrev a7Z:=(l (q (a afq (v 1))))
abbrev bVV:=(a afr Mo)
abbrev cJK:=(a (a bVV ap5) TY)
abbrev bVW:=(l (q (a cJK aGZ)))
abbrev bxw:=(l (q a7C))
abbrev arX:=(l cnF)
abbrev avD:=(l (q cH4))
abbrev a1v:=(l (q (a (v 7) ae9)))
abbrev hqf:=(a (a (a (v 4) Dp) Nm) (v 5))
abbrev b9i:=(l (q (a Dp Kw)))
abbrev coc:=(m 6 (v 4))
abbrev bxx:=(a (a coc aKX) anC)
abbrev bVX:=(m 3 Kw)
abbrev d6R:=(l (q (a (a (a bxx OK) (v 0)) bVX)))
abbrev azM:=(m (-4) (v 0))
abbrev ajJ:=(m (-32) (v 3))
abbrev b9j:=(a (a (a (a (a (a (v 4) azM) aaG) aso) ajJ) TO) (v 2))
abbrev hqg:=(q (a (a (a b9j ab5) Vk) Im))
abbrev hqh:=(a (a (a (a (v 4) azM) aaG) bqz) ajJ)
abbrev jVWc:=(a (a hqh Xa) (v 9))
abbrev bMU:=(a Dp Gu)
abbrev aEJ:=(m (-8) (v 3))
abbrev hqi:=(o (q (a (a (a jVWc Ii) Et) Im)) (q (a (a (a (a (a (a (a bMU ajz) Fd) aEJ) Et) Ii) aa7) Im)))
abbrev cJL:=(a (a (m 14 (v 4)) (m (-6) (v 5))) Gu)
abbrev hqj:=(a (a (a (a (a cJL (m (-6) La)) ddk) ac6) aOv) ai6)
abbrev d6S:=(a (a (m 76 (v 4)) (m (-42) (v 5))) aCk)
abbrev d6T:=(m (-31) (v 7))
abbrev d6U:=(m (-248) (v 3))
abbrev dei:=(a cmm aSk)
abbrev hqk:=(a (a (a (a (a (a dei bq0) aG2) ddk) ac6) aOv) ai6)
abbrev bEs:=(m 16 (v 4))
abbrev d6V:=(a (a bEs (m (-5) (v 5))) UR)
abbrev dej:=(m 5 (v 0))
abbrev blf:=(m 8 Kw)
abbrev d6W:=(m (-24) (v 3))
abbrev a70:=(a (a Rm aoG) agD)
abbrev hql:=(a (a (a (a (a a70 alG) (m (-6) Kw)) (v 7)) aMH) af7)
abbrev fec:=(a (a (a cmN aaw) (v 8)) adF)
abbrev cog:=(a Rm MQ)
abbrev hqm:=(q (a (a cog tX) Ib))
abbrev hqn:=(q (a (a (v 0) (v 8)) MT))
abbrev fed:=(a (a coa adb) aag)
abbrev hqo:=(q (a (a aKO Im) aaT))
abbrev hqp:=(a (a (a bq8 La) aaX) tX)
abbrev aYH:=(l (q (a (a IQ Mo) (v 4))))
abbrev d6X:=(l (q bw1))
abbrev d6Y:=(b 11 arX avD)
abbrev fef:=(a (a b9j ac2) Vk)
abbrev dek:=(m (-6) MB)
abbrev aoH:=(l (q (v 1)))
abbrev hqq:=(a (a (a (a (a a70 aeX) (m (-6) LH)) (v 7)) aMH) agC)
abbrev b9k:=(a (a Rm aaw) (v 8))
abbrev hqw:=(a (a (a (a (a LH a7Y) aoS) TO) (v 2)) adr)
abbrev a1w:=(m 4 (v 6))
abbrev hqx:=(a (a (a (a (a Nj a1w) ajU) aac) Gu) adP)
abbrev d6Z:=(a MU (v 6))
abbrev hqy:=(q (a (a Kw IQ) Mo))
abbrev bEt:=(m (-8) (v 6))
abbrev bEu:=(m 8 (v 6))
abbrev d60:=(a US Mr)
abbrev hqA:=(q (a (a OK (v 6)) (v 1)))
abbrev hqC:=(q (a (a La IQ) Mo))
abbrev feg:=(a (a Kp TO) (v 2))
abbrev hqD:=(a (a (a bq8 Oe) aaX) tX)
abbrev b9l:=(a afg Gu)
abbrev aOw:=(m 4 (v 7))
abbrev cJM:=(a OI KU)
abbrev dem:=(a (a (a bVV aaw) (v 8)) TO)
abbrev feh:=(a (a (a Ly aaw) (v 8)) adF)
abbrev fei:=(q (a feh aMH))
abbrev hqE:=(q (a (a (a (a (a (a Dp NW) (v 5)) aaw) (v 8)) adF) aMH))
abbrev cJN:=(a (v 9) (v 2))
abbrev deo:=(m 3 OG)
abbrev hqF:=(a (a (a (a (a (a bMU aV7) Fd) aEJ) Et) Mb) aa7)
abbrev bgw:=(m 8 (v 4))
abbrev d61:=(a OG Dp)
abbrev b9m:=(l (q d1Y))
abbrev d62:=(m (-6) OG)
abbrev cJO:=(a (a (a (m (-6) (v 6)) aEG) ap5) TY)
abbrev des:=(l (q (a (a (a (a (a KG a7Y) aoS) TO) (v 2)) ab5)))
abbrev b9n:=(l (o ax2 (q (a (a (a (a (a Mw a1w) ajU) aac) Gu) acS))))
abbrev fej:=(a (a MI TO) (v 2))
abbrev fek:=(a (a MB IQ) Mo)
abbrev hqG:=(q (a (a (a (a (a feg ab5) IQ) Mo) aaX) tX))
abbrev fel:=(q (a aUf acT))
abbrev cJP:=(l (q (a b9l KG)))
abbrev a71:=(a TO (v 2))
abbrev d63:=(a (a (a a71 ab5) bq4) aoS)
abbrev hqI:=(a (a (a (a bMU Nm) aaw) (v 8)) (v 7))
abbrev cJQ:=(a (a (a cJN Ii) (v 7)) (v 5))
abbrev bEv:=(m 10 (v 4))
abbrev deu:=(a (a bEv aKX) Gu)
abbrev b9o:=(m 3 Lr)
abbrev cJR:=(a (a (a (a Rm (m 6 (v 6))) ah2) arT) UR)
abbrev coh:=(l (q (a cJR aH4)))
abbrev d64:=(o (q aFO) (q DM))
abbrev cJS:=(b 1 agT (l (q cog)))
abbrev jVWk:=(o aMy (q (a (a (a (a (a Nm a1w) ajU) aac) Gu) acT)))
abbrev d65:=(l (q (a b80 Vk)))
abbrev cJT:=(a Mw Fd)
abbrev d66:=(l (q (a (a (a bq8 Im) aaX) tX)))
abbrev b9p:=(l (q (a cJK aFN)))
abbrev d57:=(l (q bkG))
abbrev coi:=(l (q (a Dp MB)))
abbrev bVY:=(l (q (a (a (a bxx MU) (v 0)) bDX)))
abbrev coj:=(q (a MU KG))
abbrev d58:=(a (a (a (a (a a70 ajI) dek) (v 7)) aMH) agr)
abbrev bEw:=(l bVD)
abbrev hqJ:=(q (a (a (a (a (a Hk a7Y) aoS) TO) (v 2)) aaT))
abbrev fem:=(l (o aYx (q (a (a (a (a (a Nw a1w) ajU) aac) Gu) aa7))))
abbrev fen:=(a (a coa aa7) aag)
abbrev d59:=(a Ii ajz)
abbrev d6a:=(a KG (v 7))
abbrev cok:=(l (q (a cJK aJt)))
abbrev feo:=(q (a b9l Hk))
abbrev fep:=(a (a b9j aaT) Vk)
abbrev dew:=(a Et Gu)
abbrev d6b:=(a dew Dp)
abbrev cJU:=(l (q (a cJR aT7)))
abbrev com:=(l (q (a abS Ib)))
abbrev dey:=(a aac Gu)
abbrev dez:=(a (a Rm TO) (v 2))
abbrev hqK:=(q (a (a Ii bEt) au7))
abbrev hqL:=(q (a (a Nm bEu) alS))
abbrev feq:=(a (a (a (a (a (a Nm a1w) ajU) aG2) Xy) arT) UR)
abbrev fes:=(o (q (a (a NW aaw) (v 8))) (q cmy))
abbrev fet:=(a (a (a a71 aaT) bq4) aoS)
abbrev a72:=(m 32 (v 4))
abbrev cJV:=(m (-12) (v 5))
abbrev deA:=(m (-5) (v 2))
abbrev b9q:=(m 8 Im)
abbrev cJW:=(a Rm aeU)
abbrev hpj:=(q (a (a (a (a (a (a (a Nj TO) (v 2)) ab5) IQ) Mo) aaX) tX))
abbrev d6c:=(a OK MB)
abbrev feu:=(o aDp (q d6c))
abbrev coo:=(l bU9)
abbrev cJX:=(l (q (a cJW NW)))
abbrev coq:=(l aMy)
abbrev d6d:=(a (a Rm aaX) tX)
abbrev hpk:=(a (a (a d6d ac6) aOv) (v 9))
abbrev hpm:=(a (a (a cJJ adF) aMH) Dp)
abbrev hpo:=(l (q (a (a (a (a (a Mb a7Y) aoS) TO) (v 2)) ac2)))
abbrev cou:=(l (o aFU (q (a (a (a (a (a NW a1w) ajU) aac) Gu) adb))))
abbrev fev:=(b 1 hpo cou)
abbrev d6e:=(l (q (a aWb aa7)))
abbrev d6f:=(l (q (a Mw Hk)))
abbrev hps:=(a (a (a bqr aaX) tX) MI)
abbrev d6g:=(a La aac)
abbrev a73:=(l (q (a cJK aMx)))
abbrev d7h:=(l (q (a b9l Mb)))
abbrev deB:=(q (a (a (a a71 ac2) bq4) aoS))
abbrev hpu:=(a (a (a (a (a a71 ac2) afr) Mo) aaX) tX)
abbrev fex:=(a (a (a (a bMU Nw) aaw) (v 8)) (v 7))
abbrev jVv6:=(a (a (a (a (a Dp Nw) (v 5)) aaw) (v 8)) adF)
abbrev d7i:=(a (a (a cJN Hk) (v 7)) (v 5))
abbrev deC:=(m 8 Me)
abbrev bxy:=(l (q (a cJR a1h)))
abbrev bMV:=(l bMm)
abbrev bVZ:=(l (q (a cJW Nm)))
abbrev hpw:=(o (q (a aJw GE)) (q (a Im Il)))
abbrev bV0:=(a (k 1) IK)
abbrev fey:=(o (q bV0) (q (a acs (v 3))))
abbrev hpx:=(a (a (a aUf aaX) tX) LY)
abbrev hpy:=(a (a (a bkA aaw) (v 8)) Im)
abbrev hqW:=(a (a (a (k 8) afr) Mo) aaw)
abbrev d7j:=(m (-6) LQ)
abbrev d7k:=(a acs Me)
abbrev au9:=(l (q aSc))
abbrev hqX:=(q (a (a bMd afr) Mo))
abbrev hqY:=(q (a (a (v 7) afq) (v 1)))
abbrev d7l:=(m (-6) (v 3))
abbrev aWl:=(l (o (q cog) (q (v 0))))
abbrev hqZ:=(a (a (a aoS bq4) TO) (v 2))
abbrev hq7:=(a (a (a Rm ajU) ddT) aac)
abbrev fdu:=(l (q (a (a (a bq8 MB) aaX) tX)))
abbrev d7m:=(l (q bqZ))
abbrev hq9:=(a (a (a bMU af4) Fd) aEJ)
abbrev bMW:=(m 8 MB)
abbrev d7n:=(a MB Dp)
abbrev d7o:=(l (q (a cJO aMx)))
abbrev cJY:=(m 32 (v 2))
abbrev deD:=(l (q (a aaw (v 6))))
abbrev jVwG:=(b 2 (b 1 (l (q (a (a (a (a (a (a (a (a bV0 aG2) afq) a1t) cJY) ac6) Mo) Vk) Xy))) deD) (b 3 (l (q (a (a (a (a aOw ajU) Mb) aaX) IQ))) (l (q bgg))))
abbrev hrd:=(b 6 (b 5 b9m an7) (b 7 aQH (b 8 aqp (l (o (q DM) ax2)))))
abbrev cJZ:=(m (-32) (v 2))
abbrev hrf:=(b 11 (b 10 (l (o (q (a (a (a (a Fd DM) Ly) Et) Mo)) (q (a (a (a (a (a Fd Ly) Et) (m (-8) (v 2))) Mo) Mw)))) aDr) (b 12 (l (q (a (a (a (a (a (a (a (a (a (v 3) azM) afr) aSk) cJZ) adF) (v 1)) aag) aaG) Ii))) (b 13 (l (q (a (a (a (a (a (a (a (a (a aJr bgq) Mo) a1h) aaw) aFN) Et) (m (-8) (v 2))) Ii) (v 9)))) (l (o (q (a (a (a (a (a (v 5) aaT) (v 4)) (v 1)) (v 7)) KG)) (q (a (a (a (a afQ aaT) MT) (v 7)) KG)))))))
abbrev hrg:=(b 15 (l (o (q (a (a (a (a (a ddO (m 8 (v 2))) Ib) (v 4)) (v 1)) aH7)) (q (a (a (a (a (a (m 8 (v 2)) Ib) Fd) DM) aeA) aa7)))) aT5)
abbrev d7p:=(a (a Rm ahK) ae9)
abbrev hrh:=(a (a (a (a (a d7p ac2) (m (-6) Ib)) (v 5)) (m 16 (v 2))) acS)
abbrev d7q:=(l (q (a UR Gq)))
abbrev d7r:=(a acs Mw)
abbrev hri:=(q (a (a aH5 KL) aah))
abbrev jVk1:=(l (o aFT coj))
abbrev fdw:=(q (a (a (a cJN Ib) (v 7)) (v 5)))
abbrev d7s:=(l (q (a cJO aFN)))
abbrev fdx:=(q (a cJW Nw))
abbrev deE:=(a OK TO)
abbrev d7t:=(l (q (a cJO aGZ)))
abbrev d7u:=(m (-2) apA)
abbrev fdy:=(q (a aa7 OH))
abbrev hrj:=(a (a (a ai8 LY) (v 9)) (v 3))
abbrev hrk:=(a (a (a bEe Im) aCl) adV)
abbrev bEx:=(m 2 alV)
abbrev bV1:=(m 6 Dj)
abbrev hro:=(a (a (a aih (v 3)) Kp) Ly)
abbrev hrq:=(a (a (a ars IK) KL) (v 4))
abbrev d7v:=(a (a ae9 (v 1)) DM)
abbrev deF:=(a Lr aa7)
abbrev d7w:=(o (q (a (k 3) Nm)) (q (a ahM Ii)))
abbrev deG:=(a (k 3) Nn)
abbrev jVwQ:=(o (q (a (k 9) tX)) (q (a aEB (v 8))))
abbrev hrw:=(o (q (a (k 6) Mo)) (q (a au6 (v 1))))
abbrev jVwS:=(o (q (a aOu NW)) (q (a aQy Mb)))
abbrev d7x:=(a (k 16) Gu)
abbrev jVwT:=(o (q (a (k 61) Oa)) (q (a (k (-62)) KU)))
abbrev hrA:=(o (q (a (k 33) abW)) (q (a cmY aaZ)))
abbrev d7y:=(o (q cng) (q (a ahM MB)))
abbrev fdA:=(l (o (q (a (k 9) Nm)) (q (a aEB Ii))))
abbrev d7z:=(o (q (a (k 5) NW)) (q (a an5 Mb)))
abbrev hrC:=(o (q (a aJu LY)) (q (a aYt Im)))
abbrev fdB:=(q (a aWb Vk))
abbrev hrE:=(q (a (a OG LH) (v 3)))
abbrev fdC:=(q (a (a PZ Nj) IK))
abbrev jVWv:=(l (q (a bbB abO)))
abbrev d7A:=(a a1q aaZ)
abbrev fdD:=(a (a b8j aoU) VZ)
abbrev fdE:=(q (a cmR afw))
abbrev d7B:=(a LY aG0)
abbrev deI:=(l (q (a (k 1) abD)))
abbrev feJ:=(a (a (a (a (a afq OI) adV) La) Xy) ahj)
abbrev feK:=(a (a (a (a (a afr Me) afw) OK) aaG) anC)
abbrev feL:=(a (a (a (a d2m adV) IK) (v 8)) TY)
abbrev feM:=(a (a (a (a (a Ly Me) afw) (v 3)) tX) UR)
abbrev feN:=(a (a (a (a (a (v 7) OI) Mw) abW) (v 8)) (v 2))
abbrev feO:=(o (q dbf) (q (a acp LH)))
abbrev deJ:=(a acp Rc)
abbrev cJ0:=(o (q aQw) (q Dp))
abbrev deK:=(m 4 apR)
abbrev hrF:=(q (a (a afh Vk) MQ))
abbrev hrG:=(q (a (a ai9 aag) (v 0)))
abbrev hrH:=(a (a (a ai9 Nn) (v 9)) (v 3))
abbrev cJ1:=(m 8 Lr)
abbrev cJ2:=(a acp GR)
abbrev cJ3:=(a (k 2) Gq)
abbrev feP:=(l (o (q (a (k 4) NW)) (q (a aka Mb))))
abbrev d7C:=(o (q d7r) (q bk9))
abbrev d7D:=(o (q (a (k 5) tX)) (q (a an5 (v 8))))
abbrev hrI:=(o (q (a (k 8) NW)) (q (a avA Mb)))
abbrev hrJ:=(o (q (a (k 16) IK)) (q (a a1k (v 3))))
abbrev hrK:=(o (q (a (k 13) NW)) (q (a a1j Mb)))
abbrev hrL:=(o (q (a (k 25) MT)) (q (a bkR Ib)))
abbrev feQ:=(l (q (a a7X aaG)))
abbrev jVWz:=(l (q (a Nj Xy)))
abbrev d7E:=(l (q d50))
abbrev hrM:=(q (a (a MI OG) Nj))
abbrev d7F:=(a MB tX)
abbrev hrN:=(q (a (a MB PZ) LH))
abbrev hrO:=(a (a (a Kw PZ) (v 8)) (v 6))
abbrev hrP:=(a (a (a MU OG) tX) IQ)
abbrev cJ4:=(l (q (a bqr acT)))
abbrev hrQ:=(q (a (a (a La aeA) IQ) Mb))
abbrev hrR:=(q (a (a (a OK afQ) (v 6)) NW))
abbrev hrS:=(o (q (a LY (v 6))) ddS)
abbrev ddA:=(l (q (a (a KL Ii) (v 5))))
abbrev feR:=(q (a d5Z Et))
abbrev hrT:=(o (q (a (a Kp Ri) Ly)) feR)
abbrev hrU:=(q (a (a Mr Oa) bxt))
abbrev feS:=(q (a (a Mr (v 0)) axm))
abbrev hrV:=(q (a (a Nn MQ) aKX))
abbrev hrW:=(o (q (a (a Nn KU) bxs)) hrV)
abbrev feT:=(q (a aEC b9a))
abbrev feU:=(q (a aEC (m (-16) Dj)))
abbrev feV:=(a cn4 (m 16 Dj))
abbrev feW:=(q (a Ii aH7))
abbrev d7G:=(l (q (a a4w aaT)))
abbrev hrX:=(q (a (a (a IQ NW) atd) Me))
abbrev hrY:=(q (a (a OG US) adb))
abbrev d7H:=(a PZ OH)
abbrev feX:=(a (a OH ac6) MQ)
abbrev feY:=(q (a (a (v 3) Fd) acS))
abbrev cJ5:=(l (q (a (a IK (v 7)) ab5)))
abbrev feZ:=(q (a d5h tX))
abbrev hrZ:=(q (a (a d5h IQ) adG))
abbrev d7I:=(a MI (v 6))
abbrev hr3:=(a (a (a US Nw) (v 6)) (v 4))
abbrev fe0:=(q (a a1o axm))
abbrev d7J:=(a Ni KL)
abbrev jVwt:=(o aEE (q (a bqY Mr)))
abbrev cJ6:=(o aYx (q (a (a Nj (v 6)) aeU)))
abbrev fe1:=(q (a aEH blc))
abbrev fe2:=(q (a (m (-16) Dj) (v 2)))
abbrev jVlU:=(a (a (v 1) Fd) adb)
abbrev b9r:=(a (a (v 1) Fd) acS)
abbrev hr5:=(o (q (a jVlU axk)) (q (a b9r asn)))
abbrev fe4:=(q (a Nm aFM))
abbrev d7K:=(a Rm adV)
abbrev hr6:=(o (q (a bk7 Vk)) (q (a aSh aag)))
abbrev cJ7:=(m 8 Dj)
abbrev cJ8:=(m (-8) Dj)
abbrev bxz:=(l (o (q bMd) (q (v 7))))
abbrev d7L:=(l (q (a MI Xy)))
abbrev ddB:=(l (q d4D))
abbrev jVlW:=(a (a MU LQ) MI)
abbrev ddC:=(q (a Kw tX))
abbrev fe6:=(o ddC (q (a (a Kw O3) MB)))
abbrev d7M:=(l (q (a aWb a4u)))
abbrev d7N:=(l (q (a (a (a Im aeW) IQ) KG)))
abbrev d7O:=(o (q (a aJw a7P)) (q (a (a (a LY aeX) (v 6)) Mw)))
abbrev fe7:=(l (q (a KL IQ)))
abbrev fe8:=(o (q (a Kp (v 6))) cIY)
abbrev hr7:=(b 13 fe7 (b 14 bVK (l fe8)))
abbrev ddD:=(l (q (a (a Mr Mb) (v 5))))
abbrev ddE:=(a (a Nn NW) Et)
abbrev d7P:=(l (q (a (a OH (v 0)) axm)))
abbrev d7Q:=(a (a US MQ) aKX)
abbrev d7R:=(l (q (a aEC cJ8)))
abbrev d7S:=(l (q (a cn4 (m 16 Gq))))
abbrev d7T:=(l (q (a (v 6) acT)))
abbrev ddF:=(l (q (a a4w abO)))
abbrev d7U:=(a (v 6) KG)
abbrev ddG:=(a IQ Mw)
abbrev fe9:=(a (a ddG aoT) Oe)
abbrev ffa:=(q (a dcC ab5))
abbrev ffb:=(q (a MI am6))
abbrev cJ9:=(l (q (a aaG LH)))
abbrev ffc:=(a (a Lr ac6) MQ)
abbrev ffd:=(a (a Ni adF) (v 0))
abbrev b9s:=(l (q (a (a IK (v 7)) adr)))
abbrev ffe:=(q (a (a LQ MI) tX))
abbrev hr8:=(q (a (a (a LQ MI) IQ) adG))
abbrev ddH:=(l (q (a d6Z ae9)))
abbrev fff:=(q (a (a (a (a (a Ni Nm) (v 6)) (v 4)) Hk) (v 3)))
abbrev ffg:=(q (a bgc axm))
abbrev d7V:=(o aFQ (q (a OI Mr)))
abbrev jVwy:=(o aFQ (q (a bxl OH)))
abbrev ffh:=(o (q d7I) (q (a aeW KG)))
abbrev d7W:=(l (q (a aEH cJ7)))
abbrev cKa:=(l (q (a bEp (v 2))))
abbrev ddI:=(a (a (v 1) Fd) adP)
abbrev d7X:=(a Rm aeA)
abbrev hsb:=(a (a (a (a (a (a d7X Me) Fd) acT) Mo) afg) Gu)
abbrev d7Y:=(a aWc MT)
abbrev d7Z:=(a IQ Ib)
abbrev hqM:=(o (q (a d7Y Ni)) (q (a d7Z Lr)))
abbrev cKb:=(o (q Gq) (q aH8))
abbrev cKc:=(o (q (a bDQ Xa)) (q (a a7G aah)))
abbrev ffi:=(b 1 (l (q (a bqH aaG))) (b 2 d7L ddB))
abbrev d70:=(a O3 Mr)
abbrev ffj:=(l (o aMy (q (a (a bqZ (v 6)) aeU))))
abbrev b9t:=(a acs OG)
abbrev cow:=(m 5 Gq)
abbrev cox:=(m (-5) Gq)
abbrev d72:=(m (-6) Dj)
abbrev d73:=(m (-7) Gq)
abbrev d74:=(a Rm aeW)
abbrev b9u:=(m (-6) Gq)
abbrev hqN:=(b 1 feQ (b 2 jVWz d7E))
abbrev ddJ:=(l (q (a (a MI Me) Nj)))
abbrev hqO:=(q (a (a MB OI) LH))
abbrev ffk:=(o (q d7F) hqO)
abbrev d76:=(a MU Me)
abbrev ffl:=(o aFT (q (a (a d76 tX) IQ)))
abbrev ffm:=(q (a d1N aUc))
abbrev d77:=(l (q (a (a (a d1I aeA) IQ) Mb)))
abbrev d79:=(o (q (a (a (k 3) OK) aMC)) (q (a (a (a d1M afQ) (v 6)) NW)))
abbrev d67:=(l (q (a bMo IQ)))
abbrev d68:=(o (q (a b8d (v 6))) ddS)
abbrev hqP:=(q (a (a KL Sj) (v 4)))
abbrev ffn:=(o (q (a (a Kp Tx) Ly)) feR)
abbrev deW:=(o bMm awd)
abbrev d69:=(l (q b80))
abbrev ffo:=(a (a (a IQ NW) an4) LQ)
abbrev cKd:=(l (q (a (a Me Oa) adb)))
abbrev cKe:=(l (q (a cJM ac2)))
abbrev deX:=(l (q (a Nj aoU)))
abbrev d7a:=(l (q (a daD KG)))
abbrev cKf:=(l (q (a (a Oa adF) (v 0))))
abbrev d7b:=(l (q (a (a bqZ (v 6)) ae9)))
abbrev ffp:=(q (a (a (a (a (a Oa Nw) (v 6)) (v 4)) Ib) (v 3)))
abbrev cKg:=(l (q (a Ni Im)))
abbrev deY:=(l (q (a aUd axm)))
abbrev cKh:=(o aCj cIN)
abbrev ffq:=(o (q (a jVlU aV7)) (q (a b9r axk)))
abbrev hqQ:=(q (a (a Mr Ni) bVj))
abbrev hqR:=(o (q (a (a Nn Lr) bkV)) hrV)
abbrev ffr:=(q (a Lr LY))
abbrev d7c:=(o aCj (q (a a4m Mr)))
abbrev hqS:=(a (a (a (a (a (a amf adV) OG) Fd) aa7) Mo) afg)
abbrev ffs:=(q (a a7K adV))
abbrev fft:=(a (a PZ MI) Ly)
abbrev hqT:=(q (a (a OI Oe) bVH))
abbrev hqU:=(q (a (a OI MQ) aoG))
abbrev d7d:=(l (q (a aFV a7L)))
abbrev d7e:=(l (q (a MB azL)))
abbrev hqV:=(q (a (a Rc O3) aeA))
abbrev deZ:=(l (q d5w))
abbrev hsB:=(q (a (a LQ Vk) MQ))
abbrev de7:=(a Ri Lr)
abbrev ffu:=(o aQE (q (a Tx OG)))
abbrev ffv:=(l (o aQE (q (a bkV Me))))
abbrev ffw:=(q (a (a (a afr La) aac) ahK))
abbrev d7f:=(l (q (a aKW aYB)))
abbrev d7g:=(m (-6) Sj)
abbrev d8k:=(a MI au5)
abbrev ffx:=(o (q bw4) (q LQ))
abbrev ffy:=(l (o bDT ax2))
abbrev fez:=(l (o jVCj (q (a d5l SG))))
abbrev feA:=(q (a (a Rc O3) adV))
abbrev feB:=(q (a dc4 afw))
abbrev feC:=(q (a LY aBx))
abbrev feD:=(q (a Tx Lr))
abbrev hsC:=(o aDp (q (a ddo Oa)))
abbrev jVxC:=(a (a (a LY KU) DM) tX)
abbrev de8:=(l (q (a aWb adb)))
abbrev cKi:=(l (q (a (a bbB Ly) aah)))
abbrev cKj:=(l (q (a bbB aaT)))
abbrev feE:=(q (a Vk LH))
abbrev coy:=(a cnW Xa)
abbrev d8l:=(a (v 5) aa7)
abbrev d8m:=(a d8l (v 6))
abbrev hsE:=(o awc (q (a cHY abD)))
abbrev hsF:=(a (a (a OH abD) Gq) (v 9))
abbrev hsG:=(a (a (a US VZ) GR) Dp)
abbrev hsH:=(a (a (a b8F af4) Dp) Kw)
abbrev hsI:=(o (q (a bVz a4v)) (q (a (a (a cmr ahL) (v 9)) MU)))
abbrev hsJ:=(o (q (a b8b (v 9))) cIz)
abbrev hsK:=(q (a (a PZ acN) IK))
abbrev hsL:=(q (a (a Me Tx) (m 4 aaW)))
abbrev hsM:=(o (q (a (a OI Sj) cJm)) hqU)
abbrev hsN:=(q (a (a a1r Vz) ab5))
abbrev hsO:=(q (a (a cJa auE) aaS))
abbrev hsP:=(q (a (a VZ Ri) aeA))
abbrev feF:=(q (a Kp aFS))
abbrev de9:=(l (q (a (k 1) abR)))
abbrev hsQ:=(q (a (a Oe Vk) MQ))
abbrev hsR:=(q (a (a (a (a (a Ri Nj) (v 9)) (v 3)) KG) (v 2)))
abbrev feG:=(q (a SG OG))
abbrev hsS:=(o aGX (q (a a7T Me)))
abbrev hsT:=(q (a (a (a (a (a adF Ri) aeA) Im) TO) ag2))
abbrev hsU:=(q (a (a (a (a (a ac6 Oe) afQ) LY) aac) ahK))
abbrev hsV:=(q (a (a (a (a (a (v 5) Ri) aeA) Ly) (v 9)) aeU))
abbrev hsW:=(q (a (a (a (a (a Et Oe) afQ) (v 4)) Dp) abS))
abbrev hsX:=(a (a (a (a (v 8) Ri) Nj) abE) (v 9))
abbrev hsY:=(o (q (a dc5 aaZ)) (q (a (a (a (a bEe LH) abE) acS) aaZ)))
abbrev hsZ:=(q (a (a (a (a (a (a (a (a aQB (m 7 La)) bgs) (m (-6) Rc)) DM) auE) ah2) abS) aId))
abbrev hs4:=(a (a (a afQ a4h) Mo) Dj)
abbrev hs5:=(a (a (a LH aaW) MI) abE)
abbrev hs6:=(q (a (a (a (a (a au6 agr) Im) Rc) (v 3)) abW))
abbrev hs7:=(o (q (a bqv Dj)) (q (a Oe DM)))
abbrev hs8:=(q (a (a daF Rc) aaW))
abbrev jVxe:=(q (a (a bVq SG) acN))
abbrev dfa:=(a acs Kp)
abbrev d8n:=(a acs Dp)
abbrev b8u:=(m 6 GE)
abbrev hta:=(o (q (a (a (a (a (a (a (a (a (a (a d3U KG) (v 4)) b8u) (v 9)) abD) LH) Dj) La) MB) NW)) (q (a (a (a (a (a (a (a (a (a (a dbP Mw) Ly) (m (-6) GE)) Dp) VZ) Nj) DM) OK) MI) Mb)))
abbrev feH:=(b 1 (l (q (a bqH aaG))) d7L)
abbrev htb:=(a (a (a Im O3) (v 8)) (v 6))
abbrev htc:=(a (a (a LY LQ) tX) IQ)
abbrev d8o:=(l (q (a Mr Kp)))
abbrev d8p:=(a Nn KL)
abbrev jVxi:=(o (q (a Nn (v 6))) (q d8p))
abbrev feI:=(a (a OH Mb) (v 5))
abbrev hte:=(q (a (a US Tx) Ly))
abbrev ffJ:=(q (a (a US NW) Et))
abbrev htf:=(q (a (a KU PZ) bVj))
abbrev htg:=(q (a (a KU (v 0)) axm))
abbrev hth:=(q (a (a Oa OG) bkV))
abbrev ffK:=(a (a Oa MQ) aKX)
abbrev ffL:=(q (a a7J aac))
abbrev d8q:=(l (q (a (a (v 3) Fd) adP)))
abbrev dfb:=(a PZ Mr)
abbrev hti:=(o aFQ (q (a OI OH)))
abbrev jVxo:=(o aFQ (q (a bxl KU)))
abbrev d8r:=(o aMy (q (a d7I aeU)))
abbrev dfc:=(l (q (a Fd (v 1))))
abbrev dfd:=(l (q (a (v 1) (v 7))))
abbrev ffM:=(q (a GE GR))
abbrev htk:=(o (q (a MB Fd)) hqO)
abbrev htl:=(q (a (a (a La aeA) Et) Mb))
abbrev jVxr:=(o (q (a bf8 aMC)) (q (a (a (a OK afQ) (v 5)) NW)))
abbrev hto:=(o (q (a LY (v 5))) ddS)
abbrev htp:=(o (q (a (a Kp Ri) IK)) (q (a d5Z Ly)))
abbrev htq:=(q (a (a Mr (v 0)) anE))
abbrev hts:=(o (q (a (a Nn Lr) bxs)) (q (a (a Nn MQ) aoG)))
abbrev htt:=(q (a (a d76 Fd) NW))
abbrev htu:=(a (a (a aJu IK) (v 4)) (m 16 Gq))
abbrev htw:=(a (a (a Et NW) an4) LQ)
abbrev ffN:=(q (a ac6 KG))
abbrev ffO:=(a (a KU afr) MQ)
abbrev htx:=(q (a (a Oa afq) (v 0)))
abbrev hsd:=(q (a (a MI (v 5)) aeU))
abbrev hsg:=(o (q (a aSe Xy)) (o (q (a bbK aaG)) (o (q (a Nj (v 5))) (q (a aeA Mb)))))
abbrev d8s:=(a (v 1) (v 6))
abbrev hsj:=(a (a (a Nw (v 3)) (v 9)) (v 1))
abbrev hsl:=(a (a (a (a (a (a d7K OG) IQ) acT) Mo) adG) Gu)
abbrev dfe:=(l (q (a (v 5) acT)))
abbrev hsn:=(q (a (a Me ac6) MQ))
abbrev hss:=(q (a (a OI adF) (v 0)))
abbrev hsu:=(a (a (a bVb aeW) IQ) KG)
abbrev hsv:=(o (q (a bD2 a7P)) (q (a (a (a bqM aeX) (v 6)) Mw)))
abbrev hsx:=(o (q (a deG (v 6))) (q d8p))
abbrev ffP:=(q (a daD LH))
abbrev ffQ:=(a (a bqV (v 6)) ae9)
abbrev hsA:=(a (a (a aMB (v 4)) (v 9)) (v 1))
abbrev htJ:=(o (q (a aJw Hk)) (q (a Im Nw)))
abbrev htK:=(b 4 (b 2 d5c (b 3 (l (q (a d6h Sj))) (l (o jVCj (q (a d5l Tx)))))) (b 6 (b 5 aq2 (l (q (a (a (a Mr Tx) Dj) (v 8))))) (b 7 (l (o awc (q (a (a (a Nn Sj) DM) tX)))) (l (q (a a7R acS))))))
abbrev htL:=(q (a (a Ni abR) Gu))
abbrev ffR:=(q (a (a Ni Nj) IK))
abbrev htM:=(q (a (a PZ LQ) cnl))
abbrev htN:=(q (a (a PZ MQ) ahK))
abbrev bMX:=(l (q (a aQv cnZ)))
abbrev d8t:=(l (q (a LH bMA)))
abbrev htO:=(q (a (a (a (a (a OI Mw) (v 8)) (v 2)) Ii) (v 1)))
abbrev htP:=(o aDo (q (a bxs OG)))
abbrev b8v:=(l (q (a aV0 bDS)))
abbrev htQ:=(o (q (a d8m Rc)) (q (a (a (a d48 abW) acT) Rc)))
abbrev d8u:=(l (q (a Nj bqT)))
abbrev htR:=(a (a (a (a Rm agC) La) Oe) (v 2))
abbrev ffS:=(a (a US SG) Gu)
abbrev ffT:=(q (a (a Me Oa) acS))
abbrev d8v:=(l (q (a aUd ag2)))
abbrev ffU:=(o aCj (q d7H))
abbrev htS:=(q (a (a Mr SG) Im))
abbrev ffV:=(q (a (a (a OH SG) Dj) (v 8)))
abbrev ffW:=(o awd (q (a (a (a US Rc) DM) tX)))
abbrev htT:=(a (a (a b8F af7) tX) MB)
abbrev htU:=(o (q (a bVz aSl)) (q (a (a (a cmr ai6) (v 8)) MI)))
abbrev htV:=(o (q (a b8b (v 8))) cIz)
abbrev htW:=(q (a (a PZ abE) Gu))
abbrev htX:=(o hqT (q (a (a OI MQ) ahK)))
abbrev htY:=(q (a (a a1q aaS) abO))
abbrev htZ:=(q (a (a dao asn) abW))
abbrev ht3:=(q (a (a b8j am6) aaZ))
abbrev d8w:=(l (q (a (a LQ aac) MQ)))
abbrev d8x:=(l (q (a (a O3 TO) (v 0))))
abbrev jVyS:=(q (a (a bgk (v 8)) TY))
abbrev ht5:=(b 46 (l (q (a (a (a (a (a O3 Mw) (v 8)) (v 2)) Ii) (v 1)))) (l (q de7)))
abbrev ffX:=(q (a bgo ag2))
abbrev ht6:=(a (a (a (a afq O3) adV) La) Xy)
abbrev ht7:=(q (a (a (a (a (a afr LQ) afw) OK) aaG) anC))
abbrev ht8:=(q (a (a (a (a (a (v 4) O3) adV) IK) (v 8)) TY))
abbrev ht9:=(a (a (a (a Ly LQ) afw) (v 3)) tX)
abbrev hub:=(a (a (a (a (v 7) O3) Mw) abR) (v 8))
abbrev huc:=(o (q (a d8m VZ)) (q (a (a (a d48 abR) acT) VZ)))
abbrev hud:=(q (a (a (a (a (a au6 agC) La) Sj) (v 2)) abD))
abbrev ffY:=(q (a LY aaT))
abbrev ffZ:=(q (a aFV a1h))
abbrev ff1:=(q (a a1q ab5))
abbrev ff2:=(a (a (a NW (v 3)) Ib) (v 1))
abbrev ff3:=(q (a aKW aMx))
abbrev ff4:=(a (a (a aUb aac) Xa) aoS)
abbrev huf:=(o (q (a bkA Ib)) (q (a KL MT)))
abbrev hug:=(a (a (a aSe Mb) (v 0)) (v 9))
abbrev huh:=(o aDp (q (a ddo PZ)))
abbrev hui:=(a (a (a Im PZ) Dj) (v 8))
abbrev huj:=(a (a (a LY OG) DM) tX)
abbrev ff5:=(l (o ax2 cmu))
abbrev hul:=(a (a (a OH PZ) Dj) LH)
abbrev hum:=(q (a (a (a US OG) DM) Nj))
abbrev dff:=(l (q (a a7K acT)))
abbrev d8y:=(l (q (a US abO)))
abbrev hun:=(q (a (a (a (v 8) LH) aoF) OI))
abbrev huo:=(o (q (a (a OG MU) DM)) (q (a (a (a OG MU) tX) abS)))
abbrev d8z:=(a Oa NW)
abbrev jVyk:=(a (a (a d8z (v 8)) (v 3)) GE)
abbrev huq:=(a (a (a (a afq Oa) adP) MB) Xy)
abbrev hur:=(a (a (a d3I adr) MI) aaG)
abbrev hus:=(a (a (a (a (v 5) Oa) adP) Ly) (v 8))
abbrev huu:=(a (a (a (a Et KU) adr) (v 4)) tX)
abbrev huw:=(a (a (a cHC NW) O3) (v 8))
abbrev hux:=(o (q (a (a bf0 adP) axk)) (q (a d6O asn)))
abbrev huy:=(o (q (a (a (a aSc Nj) an4) b8k)) (q (a NW LQ)))
abbrev huz:=(a (a (a aH8 Nj) KU) Dp)
abbrev huA:=(a (a (a Gq LH) Oa) (v 9))
abbrev d8A:=(o (q (a bbD Ib)) (q (a OH MT)))
abbrev dfg:=(a (k 2) Dj)
abbrev huB:=(o aFT (q (a (a MU aeX) Nn)))
abbrev huD:=(a (a (a OK Mr) DM) tX)
abbrev dfh:=(l (q (a a7J aa7)))
abbrev huE:=(q (a (a d54 af7) US))
abbrev huF:=(q (a (a Mr LY) acS))
abbrev ff6:=(q (a MI ajV))
abbrev huG:=(q (a (a Im aac) MQ))
abbrev huH:=(q (a (a LY TO) (v 0)))
abbrev hty:=(q (a (a Mr MI) DM))
abbrev jVy1:=(a (a (a bk3 MI) tX) abS)
abbrev htA:=(q (a (a (a (a (a LY Nm) (v 8)) (v 3)) GE) (v 2)))
abbrev htB:=(a (a (a (a afq LY) acS) LH) Xy)
abbrev htC:=(b 33 (l (q (a (a (a (a (a afr Im) ab5) Nj) aaG) ahK))) (l (q (a (a (a (a (a (v 5) LY) acS) Ly) (v 8)) aeU))))
abbrev htE:=(q (a (a (a (a (a Et Im) ab5) (v 4)) tX) abS))
abbrev htF:=(q (a (a (a (a (a (v 7) LY) Nm) Oa) (v 8)) (v 3)))
abbrev htG:=(b 39 (l (q (a aKW aFN))) (l (o (q (a (a bf0 acS) aqA)) (q (a (a bf0 adP) aoF)))))
abbrev htH:=(b 41 (l (q (a adb KL))) (l (o (q (a (a (a aSc Mw) ai6) bbJ)) (q (a Nm KU)))))
abbrev htI:=(a (a (a (a (a ahM LH) aac) Xa) aoS) a4z)
abbrev huT:=(a (a (a aH8 MB) Nn) Gu)
abbrev huU:=(a (a (a Gq MI) Mr) (v 2))
abbrev dfi:=(a (k 3) DM)
abbrev d8B:=(a ahM Dj)
abbrev ff7:=(b 1 dbq (b 2 (l d3C) (l (q (a Nn GE)))))
abbrev huV:=(a (a (a Lr af4) DM) La)
abbrev huW:=(a (a (a Ni ahL) Dj) OK)
abbrev d8C:=(a OG DM)
abbrev ff8:=(o (q jVav) daH)
abbrev ff9:=(a (a Me Kw) (v 5))
abbrev fga:=(q (a (a OI MU) Et))
abbrev fgb:=(a (a LQ (v 0)) axm)
abbrev fgc:=(q (a (a O3 MQ) aKX))
abbrev fgd:=(q (a aEC a1h))
abbrev fge:=(q (a aEC bMQ))
abbrev fgf:=(q (a dcr a1u))
abbrev d8D:=(a Dj La)
abbrev dfj:=(l (q (a aa7 Im)))
abbrev fgg:=(a (a (v 3) GR) agC)
abbrev fgh:=(q (a b8I ajI))
abbrev fgi:=(q (a d6t ae9))
abbrev fgj:=(q (a (v 5) Im))
abbrev huX:=(a (a (a adF LY) aag) anE)
abbrev huY:=(a (a (a ac6 Im) Vk) aoG)
abbrev fgk:=(a (a (a MI (v 4)) Ib) (v 1))
abbrev fgl:=(q (a aEH aMx))
abbrev fgm:=(q (a bMQ (v 2)))
abbrev fgn:=(l (o (q (a cHP acS)) (q (a aKO ab5))))
abbrev fgo:=(l (o (q (a a1n Ly)) (q (a KG (v 4)))))
abbrev huZ:=(b 9 (l (q (a a1o aeA))) (l (q (a Oa afQ))))
abbrev jVzH:=(b 11 (l (q (a aUd aMG))) (l (q huV)))
abbrev hu5:=(b 13 (l (o (q (a a4p a4v)) (q huW))) (l (q d8C)))
abbrev hu6:=(q (a (a a7C Dj) aeU))
abbrev aQI:=(m 64 (v 3))
abbrev aYI:=(l (q (a (a jVWa aQI) aag)))
abbrev dfk:=(l (q (a (a (a (a (a (a (a aSh Nw) (v 5)) aaw) (v 8)) adF) aQI) aah)))
abbrev hu7:=(q (a (a aKO La) aaT))
abbrev d8E:=(l (q bqV))
abbrev hu8:=(a (a (a bxx Mw) (v 0)) aWa)
abbrev aDt:=(m (-96) (v 3))
abbrev hvc:=(q (a (a (a (a (a (a (a (a (a alG TO) (v 2)) azM) aaG) aso) aDt) (v 4)) Vk) MB))
abbrev hve:=(q (a (a (a (a (a (a (a (a (a alG TO) (v 2)) aso) aDt) (v 4)) azM) aaG) Xa) MB))
abbrev cno:=(a (a bgw afg) (v 2))
abbrev d8F:=(m (-5) KG)
abbrev hvf:=(a (a (a (a (a (a cno d8F) aaw) ap5) adr) Fd) ajJ)
abbrev hvg:=(a (a (a a70 aYD) aaX) arT)
abbrev hvh:=(a (a (a bV0 aaw) (v 6)) agD)
abbrev cKk:=(m 64 (v 2))
abbrev hvl:=(q (a (a bbH MB) aag))
abbrev hvm:=(b 5 (l (q (a (a (a (a aOw ajU) LH) aaX) IQ))) (l (q a1r)))
abbrev fgp:=(a (a (m 6 (v 3)) aoG) au7)
abbrev jVzT:=(a (a (a fgp Nm) (v 0)) bbA)
abbrev hvq:=(a (a (a (a (a aeX adF) (v 1)) azM) afr) aSk)
abbrev cKl:=(m (-96) (v 2))
abbrev fgq:=(q (a Vk KG))
abbrev cnp:=(q a4w)
abbrev hvr:=(b 21 (l (q (a (a (a (a (a (a (a (a (a (a d7p aSg) aaX) bqz) a4u) adb) (v 5)) cJY) adV) Xa) adP))) coq)
abbrev hvs:=(q (a (a hvh cKk) Xy))
abbrev hvu:=(b 4 (l (q (a (a (a (a aOw ajU) KG) aaX) IQ))) (l (q a1q)))
abbrev hvw:=(a (a (a fgp Nw) (v 0)) aYz)
abbrev b8w:=(l aYx)
abbrev dfl:=(l (q (a (a fec aQI) aag)))
abbrev hvx:=(q (a (a (a bxx NW) (v 0)) aSg))
abbrev hvy:=(q (a (a (a (a (a (a (a (a cno (m (-5) Mb)) aaw) ap5) ab5) Fd) ajJ) afQ) aT4))
abbrev dfm:=(a (a acp aoG) agD)
abbrev hvz:=(b 10 (b 5 (b 2 (b 1 dfl (l (q (a (a aH5 Kw) aah)))) (b 3 at1 (b 4 fdu a7Z))) (b 7 (b 6 b9p d7m) (b 8 avD (b 9 atY aqo)))) (b 15 (b 12 (b 11 aSj awe) (b 13 (l hvx) (b 14 (l (q (a (a (a (a (a (a (a (a (a (a (k 2) ajI) TO) (v 2)) azM) aaG) aso) aDt) (v 4)) Vk) LH))) (l (q (a Xa LH)))))) (b 17 (b 16 (l hvy) (l (q (a bEq KG)))) (b 18 au9 (b 19 (l (q (a (a (a (a (a (a (a (a (a (a dfm aWa) aaX) arT) aT3) acS) (v 7)) art) aeA) aa7) adV))) (l aFU))))))
abbrev bV2:=(a (a (k 1) ap5) TY)
abbrev hvA:=(b 4 at1 (b 5 (l (q (a (a (a bV2 La) aaX) tX))) a7Z))
abbrev bV3:=(l (q (a (a a4w Mo) (v 4))))
abbrev dfn:=(a (a (a aCh coc) aKX) anC)
abbrev hvB:=(a (a (a (a (a (a ai6 TO) (v 2)) azM) aaG) aso) aDt)
abbrev bV4:=(a (a avA aoG) agD)
abbrev hvC:=(a (a (a (a (a (a bV4 bgf) aaX) arT) aQG) adV) (v 7))
abbrev dfo:=(l (q (a (a aKO Mr) aah)))
abbrev hvD:=(q (a (a acS OH) aaT))
abbrev fgr:=(q (a (a (a bV2 KL) aaX) tX))
abbrev b8x:=(l (q (a (a (k 3) (v 7)) ae9)))
abbrev fgs:=(a (a (a (a (a (a (a (a ajV TO) (v 2)) azM) aaG) aso) aDt) (v 4)) Vk)
abbrev dfp:=(l (q (a fgs Im)))
abbrev hvE:=(a (a (a bV4 bVX) aaX) arT)
abbrev hvF:=(a (a (a (a hvE a4s) aeW) (v 7)) art)
abbrev hvG:=(a (a (a hvF af7) acT) agr)
abbrev fgt:=(l (q (a (a (a bV2 Kw) aaX) tX)))
abbrev hvH:=(b 5 (b 2 (b 1 aYI dfk) (b 3 (l hu7) (b 4 at1 fgt))) (b 8 (b 6 a7Z (b 7 a73 d8E)) (b 9 awe (b 10 avC arU))))
abbrev dfq:=(a (a (a aOu coc) aKX) anC)
abbrev hvI:=(q (a (a (a dfq Mw) (v 0)) aWa))
abbrev dfr:=(a (a (a aQz bgw) afg) (v 2))
abbrev hvJ:=(a (a (a (a (a (a (a (a dfr d8F) aaw) ap5) adr) Fd) ajJ) aeX) a1p)
abbrev hvK:=(a (a (a (a (a (a (a (a bV4 aYD) aaX) arT) aWd) adP) (v 7)) art) aeW)
abbrev hvL:=(b 16 (b 13 (b 12 au8 (l hvI)) (b 14 (l hvc) (b 15 (l hve) (l (q (a aa7 MB)))))) (b 19 (b 17 (l (q hvJ)) (b 18 (l (q (a aIc LH))) au9)) (b 20 (l (q (a (a hvK acT) aeA))) (b 21 (l ax2) aWl))))
abbrev hvM:=(q (a (a (a (a (a (a (a Ii a7Y) aoS) azM) aaG) ap5) TY) KL))
abbrev hvN:=(a (a (a Mw bEc) Fd) ajJ)
abbrev hvO:=(q (a (a Mw bEq) Fd))
abbrev hvP:=(q (a (a aH5 Mr) aah))
abbrev cKm:=(m 128 (v 3))
abbrev hvQ:=(o bD1 (q (a dem (m 64 Hk))))
abbrev hvR:=(a (a (a (a Dp MT) Et) Fd) Gu)
abbrev dft:=(a (a (a (a Dp Et) Fd) ajJ) Gu)
abbrev fgu:=(a (a (a (a (a (a (a (a cno (m (-5) Kw)) aaw) ap5) aeX) Fd) ajJ) ai6) aYA)
abbrev cKn:=(a (a (m 148 (v 4)) (m (-16) (v 5))) UR)
abbrev bgx:=(m 48 (v 0))
abbrev bq9:=(m 50 (v 9))
abbrev d8G:=(l (q (a (a (a (a (a (a (a cKn (m (-92) Kw)) bgx) bq9) (m 50 Mr)) aso) aDt) (m 25 Im))))
abbrev d8H:=(l (q (a bEq La)))
abbrev dfu:=(l (q (a (v 9) (m 16 OH))))
abbrev d8I:=(l (q (a a71 ajV)))
abbrev hvS:=(a (a (a (a (a (a (a (a a70 bVX) aaX) arT) a4s) aeW) (v 7)) art) af7)
abbrev hvT:=(a (a (a MI bEc) Fd) ajJ)
abbrev hvU:=(q (a (a (a amf MI) aQF) Fd))
abbrev fgv:=(b 13 avD ape)
abbrev fgw:=(a (a (a (a (k 32) afr) Mo) aaw) (v 8))
abbrev hvV:=(q (a (a Ii ajJ) Nn))
abbrev hvW:=(a (a (a (a (a (a (a cKn (m (-92) La)) bgx) bq9) (m 50 Mr)) aso) aDt) (m 25 KL))
abbrev fgx:=(q (a (a a7X bEt) au7))
abbrev fgy:=(o (q (a (a bkL bEu) alS)) (q (a (a (a (a (a (a (a Nj a1w) ajU) aG2) Xy) arT) UR) Oa)))
abbrev fgz:=(o (q (a (a MI aaw) (v 8))) d3n)
abbrev hvX:=(a (a (a (a (a (a aSh Nm) (v 5)) aaw) (v 8)) adF) aQI)
abbrev huI:=(q (a (a aMB Lr) aaT))
abbrev bEy:=(m (-8) Kw)
abbrev huJ:=(a (a (a bq8 KU) aaX) tX)
abbrev ffz:=(q (a a7J aOw))
abbrev ffA:=(a (a (a (a (a (k 1) afr) Mo) aaw) (v 8)) TO)
abbrev huK:=(o aMy (q (a ffA dc7)))
abbrev ffB:=(q (a Dp Im))
abbrev d8J:=(l (q (a (a (a bxx Kp) (v 0)) bgt)))
abbrev huL:=(a (a (a (a (a (a aoT TO) (v 2)) azM) aaG) aso) aDt)
abbrev huM:=(a (a (a huL (v 4)) Vk) OH)
abbrev huN:=(q (a (a (a (a (a (a (a (a cno (m (-5) KL)) aaw) ap5) ai6) Fd) ajJ) atd) bgl))
abbrev ffC:=(a (a (m 21 (v 4)) aKX) UR)
abbrev huO:=(a (a (a (a (a (a (a (a ffC (m (-12) KL)) aG2) ap5) bgl) bgt) Fd) ajJ) atd)
abbrev huP:=(a (a (a (a (a (a (a cKn (m (-92) KL)) bgx) bq9) (m 50 Lr)) aso) aDt) (m 25 OH))
abbrev dfv:=(a (a (m 76 (v 4)) cJV) (m (-10) (v 2)))
abbrev b8y:=(m 20 (v 0))
abbrev ffD:=(a (a (a (a (a (a (a (a a70 bqS) aaX) arT) bqY) af7) (v 7)) art) arS)
abbrev huR:=(q (a (a ffD adb) ajz))
abbrev d8K:=(l (q (a (a (a bq8 OH) aaX) tX)))
abbrev huS:=(a (a (a (k 33) afr) Mo) aaw)
abbrev dfw:=(l (q (a Dp La)))
abbrev jV0A:=(a (a (a (a (a (a (a (a an4 TO) (v 2)) azM) aaG) aso) aDt) (v 4)) Vk)
abbrev ffE:=(q (a aa7 Mr))
abbrev hbl:=(a (a (a (a (a (a (a cKn (m (-92) Im)) bgx) bq9) (m 50 KU)) aso) aDt) (m 25 Mr))
abbrev cKo:=(a amf (v 7))
abbrev hbm:=(a (a (a cJ1 blf) ajJ) OK)
abbrev hbn:=(l (q (a (v 9) (m 16 Lr))))
abbrev hbo:=(a (a (a a70 bgt) aaX) arT)
abbrev hbp:=(a (a (a (a (a (v 9) Ib) Et) aaX) tX) ac6)
abbrev blg:=(m (-64) (v 3))
abbrev hbs:=(a (a (a (a (a (a (a (a (k 2) ajV) TO) (v 2)) azM) aaG) aso) aDt) (v 4))
abbrev hbt:=(a (a (a (a (a (a (a (a ffC (m (-12) Kw)) aG2) ap5) aYA) bDX) Fd) ajJ) ai6)
abbrev hbu:=(a (a (a (a (a (a (a (a dfv (m (-44) Kw)) b8y) blc) cnY) (m 12 MB)) Fd) ajJ) aSl)
abbrev hbv:=(b 1 (l (q (a (a bk9 bEt) au7))) (l (o (q (a (a a1n bEu) alS)) (q (a (a (a (a (a (a (a Mw a1w) ajU) aG2) Xy) arT) UR) US)))))
abbrev hbx:=(q (a (a Nj aaw) (v 8)))
abbrev cKp:=(a Nj KG)
abbrev ffF:=(q (a (a (a MI bVB) Fd) ajJ))
abbrev hby:=(q (a (a (a amf MI) aIc) Fd))
abbrev d8L:=(a aKO KU)
abbrev d8M:=(a MU LH)
abbrev ffG:=(q (a bqr aOw))
abbrev ffH:=(l (o aEA cHy))
abbrev hbz:=(q (a (a Kw aOw) cKm))
abbrev hbA:=(q (a (a (a (a (a (a (v 9) Hk) Et) aaX) tX) ac6) blg))
abbrev ffI:=(l (o (q (a (a (a bk7 Hk) Et) Ly)) hbA))
abbrev d8N:=(l (q (a (a (a bxx LY) (v 0)) a4t)))
abbrev hbB:=(a (a (a (a (a (a (a (a (k 2) an4) TO) (v 2)) azM) aaG) aso) aDt) (v 4))
abbrev bxA:=(m 8 KU)
abbrev hbC:=(a (a (a (a (a (a (a (a dfv (m (-44) Im)) b8y) blc) bxA) (m 12 La)) Fd) ajJ) aYA)
abbrev fgK:=(a (a (a (a (a (a (a (a (a (a dfm bgt) aaX) arT) a4y) agr) (v 7)) art) ajz) acT) af4)
abbrev hbD:=(o (q (a (a cng bEu) alS)) (q (a (a (a (a (a (a (a cnh a1w) ajU) aG2) Xy) arT) UR) PZ)))
abbrev hbE:=(q (a (a d3o aaw) (v 8)))
abbrev hbF:=(a (a OK (m (-8) LQ)) Fd)
abbrev dfx:=(a (a (k 2) afg) Gu)
abbrev dfy:=(l (q (a dfx Mb)))
abbrev hbG:=(o awd (q (a US La)))
abbrev hbH:=(o aYx (q (a dem (m 64 Ii))))
abbrev fgL:=(a (a (k 16) bgw) afg)
abbrev fgM:=(a (a (a (k 265) (m 148 (v 4))) (m (-16) (v 5))) UR)
abbrev hbI:=(a (a (a (k 131) (m 76 (v 4))) cJV) (m (-10) (v 2)))
abbrev hbJ:=(a (a (a (a (a (a (a (a (a bV4 b8Y) aaX) arT) bxl) ajz) (v 7)) art) aqA) acT)
abbrev hbK:=(q (a (a aKO Mr) aaT))
abbrev hbL:=(q (a (a cJT bEc) bkY))
abbrev fgN:=(b 9 a73 bV3)
abbrev fgO:=(o (q (a feh aQI)) (q (a jVv6 aQI)))
abbrev hbM:=(a (a (a (a (a (a (a (a ajV TO) (v 2)) aso) aDt) (v 4)) azM) aaG) Xa)
abbrev fgP:=(q (a aIc La))
abbrev hbN:=(q (a (a (a (a (a bk0 bkF) ajJ) MI) (v 9)) Hk))
abbrev hbO:=(a (a (a (a (a Ii a7Y) aoS) TO) (v 2)) abO)
abbrev hbP:=(a (a (a Nj b8L) Fd) ajJ)
abbrev hbQ:=(q (a (a Nj bEq) Fd))
abbrev fgQ:=(q (a (a (a bV2 Mr) aaX) tX))
abbrev fgR:=(q (a dfx Ii))
abbrev fgS:=(o aDp (q (a OK LH)))
abbrev hbR:=(a (a (a (a (a (a (a (a atd TO) (v 2)) azM) aaG) aso) aDt) (v 4)) Vk)
abbrev fgT:=(q (a hbR KL))
abbrev d8O:=(a (a (a (k 209) (m 148 (v 4))) (m (-16) (v 5))) UR)
abbrev hbS:=(a (a (a bV4 a4t) aaX) arT)
abbrev hbT:=(a (a (a (a hbS bkz) agC) (v 7)) art)
abbrev hbU:=(q (a (a (a (a (a Kw a7Y) aoS) TO) (v 2)) afQ))
abbrev hbV:=(q (a (a (a (a (a MU a1w) ajU) aac) Gu) aeA))
abbrev fgU:=(q (a (a jVWa aQI) aah))
abbrev hbW:=(a (a (a (a (a (a aSh Nj) (v 5)) aaw) (v 8)) adF) aQI)
abbrev d8P:=(m (-8) Mr)
abbrev d8Q:=(a Dp Nj)
abbrev hbX:=(a (a (a bMU Nj) aaw) (v 8))
abbrev dfz:=(a (k 2) Tx)
abbrev dfA:=(a acp Sj)
abbrev hbY:=(o (q (a NW Gq)) (q (a a7M GR)))
abbrev b8z:=(m (-8) MB)
abbrev d8R:=(a (k 2) LH)
abbrev hbZ:=(o (q (a (k 5) Ly)) (q (a an5 (v 4))))
abbrev hb5:=(o aFU (q (a (a (a (a (a (a (a a7I TO) (v 2)) ac2) IQ) Mo) aaX) tX)))
abbrev jV0o:=(q (a (a hpu ac6) blg))
abbrev d8S:=(l (q (a (a (a fex art) Dj) dbJ)))
abbrev dfB:=(o (q (a (a (a (v 9) Hk) Et) Ly)) hbA)
abbrev fgV:=(a (a hvS acT) agr)
abbrev hb7:=(q (a (a fec aQI) aah))
abbrev hb8:=(q (a (a hbB Xa) Mr))
abbrev fgW:=(q (a aIc KL))
abbrev fgX:=(l (o axY (q (a (a (a (a (a (a (a Nj TO) (v 2)) ac2) IQ) Mo) aaX) tX))))
abbrev fgY:=(q (a a7X aa7))
abbrev hca:=(q (a (a aKO OH) aah))
abbrev fgZ:=(l (o deB (q (a (a (a (a (a (a (a dez ac2) afr) Mo) aaX) tX) ac6) blg))))
abbrev dfC:=(l (q (a (a (a fex art) GE) dbJ)))
abbrev fg0:=(a (a (k 37) (m 21 (v 4))) aKX)
abbrev d8T:=(l (q (a aIc Im)))
abbrev hcb:=(a (a (a hbT af4) acT) af7)
abbrev hcd:=(q (a (a (a (a (a (a (a Mw TO) (v 2)) abO) IQ) Mo) aaX) tX))
abbrev d8U:=(a NW Fd)
abbrev jV0u:=(a (a (a a71 abO) bq4) aoS)
abbrev d8V:=(l (q (a cJR azK)))
abbrev jV0v:=(q (a (a Hk IQ) Mo))
abbrev hch:=(q (a (a (a (a (a Hk aac) Gu) aa7) afq) (v 1)))
abbrev jV0x:=(q (a (a bbH Kw) aag))
abbrev fg1:=(q (a bqt LH))
abbrev hck:=(l (q (a (v 9) (m 16 La))))
abbrev hcm:=(a (a (a Nj bEc) Fd) ajJ)
abbrev jV00:=(a (a (a amf Nj) aIc) Fd)
abbrev ha8:=(q (a (a KG bMT) d6r))
abbrev fg2:=(o aFT (q d8M))
abbrev ha9:=(q (a (a (a (a (a (a Fd DM) (v 4)) aaw) (v 6)) agD) cKk))
abbrev bEz:=(m (-16) (v 4))
abbrev jV03:=(a (a (m 148 (v 3)) bEz) aoS)
abbrev hbe:=(q (a (a bbH La) aag))
abbrev dfD:=(m (-8) Im)
abbrev hbf:=(a (a (a Nw Fd) dfD) bMQ)
abbrev fg3:=(a (a (k 1) aac) Gu)
abbrev hbg:=(o (q fet) (q (a (a (a (a (a (a (a fg3 aa7) afq) (v 1)) aaw) (v 8)) adF) aQI)))
abbrev hbh:=(q (a (a hvK Xa) aeA))
abbrev jV08:=(o (q (a IQ Mo)) (q (a aWc (v 1))))
abbrev hbj:=(a (a (a (k 13) bgw) afg) (v 2))
abbrev fg4:=(q (a Nj Ii))
abbrev hcD:=(o aFU (q (a (a (a (a (a (a (a NW TO) (v 2)) ac2) IQ) Mo) aaX) tX)))
abbrev fg5:=(l (o deB (q (a (a (a (a (a (a (a dey adb) afq) (v 1)) aaw) (v 8)) adF) aQI))))
abbrev fg6:=(a (a (k 16) Dp) Gu)
abbrev hcE:=(l (q (a (a (a (a (a (a (a fg6 Nm) aaw) (v 8)) (v 7)) art) Ib) (m 32 Mb))))
abbrev hcF:=(a (a (a (a (a (a (v 9) Ii) Et) aaX) tX) ac6) blg)
abbrev jV1D:=(o (q (a (a (a (v 9) Ii) Et) Ly)) (q hcF))
abbrev hcH:=(b 1 (l (o ax2 (q (a (a (a (a (a (a (a Mw TO) (v 2)) ac2) IQ) Mo) aaX) tX)))) (l (q (a bk9 aa7))))
abbrev hcI:=(q (a (a d8U d4B) bEy))
abbrev dfE:=(m 8 OG)
abbrev hcJ:=(a (a (a dfE blf) ajJ) LY)
abbrev hcK:=(q (a (a hbs Vk) KL))
abbrev hcL:=(a (a (a (a (a (a dfm a4t) aaX) arT) a4s) agC) (v 7))
abbrev hcM:=(o (q d63) (q (a (a (a (a (a (a (a dey acS) afq) (v 1)) aaw) (v 8)) adF) aQI)))
abbrev hcN:=(q (a (a Hk ajJ) Nn))
abbrev hcO:=(a (a (a (a (a (a fg6 Nw) aaw) (v 8)) (v 7)) art) GE)
abbrev fg7:=(q (a (a (a hqI art) Ib) (m 32 Mb)))
abbrev cnq:=(m 8 La)
abbrev hcP:=(o (q d63) (q (a (a (a (a (a (a (a dez ab5) afr) Mo) aaX) tX) ac6) blg)))
abbrev hcQ:=(o aMy (q (a dem dc7)))
abbrev dfF:=(m (-8) VZ)
abbrev d8W:=(l (q (a (a (a (a Et (v 2)) (v 6)) Ly) MQ)))
abbrev cKq:=(l (q (a cJW Mo)))
abbrev d8X:=(q (a (a (a (a (a ae9 agD) ajJ) UR) IQ) aaw))
abbrev fg8:=(q (a (a ae9 (v 5)) ajJ))
abbrev d8Y:=(b 1 d8W (b 2 cKq (l (o d8X (o fg8 fg8)))))
abbrev hcR:=(q (a (a adG Et) art))
abbrev hcS:=(a (a (a UR IQ) aaw) (v 5))
abbrev hcT:=(o hcR (o hcR (q hcS)))
abbrev aDu:=(m 16 (v 1))
abbrev d8Z:=(l (q (a (a (k 7) IQ) aDu)))
abbrev cJr:=(q (a (a (a Rm adG) Et) art))
abbrev hcU:=(o cJr (q (a (a (a Rm ae9) (v 5)) ajJ)))
abbrev hcV:=(b 4 (l hcT) (b 5 d8Z (l hcU)))
abbrev bV5:=(a (k 1) TY)
abbrev hcW:=(a (a (a (a bV5 aag) Et) aaX) aaG)
abbrev hcX:=(a (a (a (a UR Vk) (v 5)) aaw) Xy)
abbrev d80:=(l (q (a Gq tX)))
abbrev cJs:=(l (o (q (a GR (v 8))) (q GR)))
abbrev aBy:=(m (-16) (v 1))
abbrev hcY:=(q (a (a amf GE) aBy))
abbrev dfG:=(l (o (q (a GE DM)) hcY))
abbrev hcZ:=(b 4 cJs (b 5 (l (q (a Il Dj))) dfG))
abbrev bxB:=(l (q (a a7G TO)))
abbrev cJt:=(a Et TY)
abbrev d82:=(a (v 7) Gu)
abbrev cnr:=(l (q (a (a (a d82 DM) (v 5)) (v 0))))
abbrev d83:=(a Fd (v 2))
abbrev cns:=(l (q (a (a (a d83 Dj) Et) MQ)))
abbrev a1f:=(l (q (a (v 3) Et)))
abbrev a74:=(m 32 (v 1))
abbrev d84:=(l (q (a (a (a (a (a d7x DM) aaw) (v 7)) Gq) a74)))
abbrev b8A:=(a (v 6) Gu)
abbrev b8B:=(l (q (a b8A aa7)))
abbrev cJu:=(m (-7) (v 2))
abbrev d85:=(a (a (a a4l ahK) axm) cJu)
abbrev aYJ:=(m 96 (v 4))
abbrev aYK:=(m (-80) (v 1))
abbrev cJv:=(l (q (a (a (a (a (a (a (a d85 Vk) ac6) aYJ) aYK) aaX) IQ) arT)))
abbrev fg9:=(q (a (a (k 7) DM) aDu))
abbrev a1g:=(m (-32) (v 4))
abbrev jVfv:=(q (a (a agD (v 7)) a1g))
abbrev bEA:=(l jVfv)
abbrev fha:=(q (a (a afg Fd) a72))
abbrev bMY:=(l fha)
abbrev aT6:=(l (q MQ))
abbrev hc4:=(b 19 bEA (b 20 bMY aT6))
abbrev bgy:=(m (-8) (v 1))
abbrev fhb:=(q (a (a ahM (v 9)) bgy))
abbrev fhc:=(q (a (a (k 3) Dp) aSn))
abbrev dfH:=(a (k 2) UR)
abbrev bEB:=(m (-10) (v 4))
abbrev hc6:=(q (a (a (k 1) adG) ah2))
abbrev hc7:=(q (a (a acs ae9) aEG))
abbrev dfI:=(o hc6 hc7)
abbrev hc8:=(b 1 (l (q hcW)) (l (q hcX)))
abbrev d87:=(l (q (a TY MQ)))
abbrev aYL:=(l (q bD0))
abbrev hc9:=(q (a (a acs aEG) ae9))
abbrev hdc:=(q (a (a (k 1) ah2) adG))
abbrev bV6:=(l (o hc9 hdc))
abbrev dfJ:=(l (q (a (a (k 8) IQ) aDu)))
abbrev jV1d:=(b 4 (l hcT) (b 5 dfJ (l hcU)))
abbrev fhd:=(b 3 d80 (b 4 cJs dfG))
abbrev d88:=(q (a (a amf Dj) aBy))
abbrev fhe:=(l (q (a (a (k 8) DM) aDu)))
abbrev fhf:=(b 15 (l d88) fhe)
abbrev jV1e:=(q (a (a d5U Dp) bgy))
abbrev hdi:=(q (a (a d5T (v 9)) aSn))
abbrev hdj:=(a (a (a bV5 aah) Et) aaX)
abbrev fhg:=(l (q (a GE tX)))
abbrev bV7:=(l (o (q (a Il (v 8))) (q Il)))
abbrev hdk:=(a (a (a (a (v 3) aaX) agD) (v 7)) a1g)
abbrev d89:=(l (q (a hdk aac)))
abbrev d9a:=(l (q (a (a (k 8) MT) aDu)))
abbrev fhh:=(q (a d2W aBy))
abbrev b8C:=(l (o (q (a Ib GR)) fhh))
abbrev d8a:=(l (q (a Gq Vk)))
abbrev blh:=(l (q (a bkP aag)))
abbrev bV8:=(l (q (a (a (a d82 GR) (v 5)) (v 0))))
abbrev bV9:=(l (q (a (a (a d83 Gq) Et) MQ)))
abbrev dfK:=(l (q (a (a (a (a (a d7x GR) aaw) (v 7)) GE) a74)))
abbrev hdo:=(a (a (a (a IK aaw) afg) Fd) a72)
abbrev d8b:=(l (q (a hdo TO)))
abbrev bli:=(l (q (a b8A acT)))
abbrev hdp:=(a (a (a (a (a (a d85 Xa) ac6) aYJ) aYK) aaX) IQ)
abbrev cJw:=(q (a (a amf Gq) aBy))
abbrev jVXr:=(l (q (a (a (k 8) GR) aDu)))
abbrev bMZ:=(m (-8) (v 4))
abbrev fhi:=(l (o hdc hc9))
abbrev dfM:=(l (q (a aSh Xy)))
abbrev dfN:=(b 1 (l (o (q (a Dj Dp)) d88)) (b 2 dfM aoH))
abbrev cnu:=(l (q (a (a (a d83 (v 9)) Et) MQ)))
abbrev d8c:=(l (q (a (a Rm ae9) Mo)))
abbrev jV1k:=(a (a (a (a (a agD adF) a1g) UR) Dp) aaw)
abbrev jV1l:=(b 7 d8c (b 8 a1f (l (o (q jV1k) (o jVfv jVfv)))))
abbrev hdt:=(q (a (a (a UR Dp) aaw) (v 7)))
abbrev hdw:=(l (o fha (o fha hdt)))
abbrev dfO:=(l (q (a b8A Vk)))
abbrev jVP6:=(q (a (a (a Rm afg) Fd) a72))
abbrev hdx:=(a (a (a Rm agD) (v 7)) a1g)
abbrev d8d:=(a (k 32) afg)
abbrev cJx:=(m 64 (v 1))
abbrev d8e:=(l (q (a (a (a (a d8d Il) aaw) TY) cJx)))
abbrev dfP:=(l (q (a (a aeU (v 7)) a1g)))
abbrev d8f:=(l (q (a (a avA Dj) aBy)))
abbrev d8g:=(a acs MQ)
abbrev d8h:=(a (k 1) (v 0))
abbrev cJy:=(a (k 2) TY)
abbrev jV1p:=(o (q (a Ii Nw)) (q (a Ii UR)))
abbrev hdz:=(a (a (a bV5 aaT) Et) aaX)
abbrev hdA:=(a (a (a UR aa7) (v 5)) aaw)
abbrev hdB:=(o (q (a NW (v 8))) aFU)
abbrev jV1t:=(q (a (a (k 8) Mw) aDu))
abbrev hdE:=(o (q (a KG Il)) (q (a (a amf KG) aBy)))
abbrev bEC:=(a (k 1) UR)
abbrev fhj:=(a (a (a (a bEC aaT) Et) aaw) Vk)
abbrev fhk:=(a (a (a (a TY aa7) (v 5)) aaX) aag)
abbrev fhl:=(q (a LH DM))
abbrev hdF:=(o (q (a Nj Dj)) axY)
abbrev cnw:=(l (q (a bbH aah)))
abbrev fhm:=(q (a (a (a d82 Il) (v 5)) (v 0)))
abbrev fhn:=(q (a (a (a d83 GE) Et) MQ))
abbrev fho:=(a (a (a (a d8d Nm) aaw) TY) cJx)
abbrev hdH:=(a (a (a d7x Il) aaw) (v 7))
abbrev hdI:=(q (a (a hdH Mb) a74))
abbrev d8i:=(l (q (a (a avA GE) aBy)))
abbrev hdJ:=(o (q (a aQC (v 8))) (q (a Dj tX)))
abbrev cnx:=(a Rm UR)
abbrev hdL:=(a (a (a cnx aa7) (v 5)) aaw)
abbrev fhp:=(a (a (a (a TY aaT) Et) aaX) aaG)
abbrev fhq:=(l (q (a (a (a (a aYE (v 2)) (v 6)) Ly) MQ)))
abbrev hcn:=(a (a (a (a (a (a (k 2) ae9) agD) ajJ) UR) IQ) aaw)
abbrev cny:=(q (a (a (a (k 1) ae9) (v 5)) ajJ))
abbrev hco:=(b 2 cKq (l (o (q hcn) (o cny cny))))
abbrev hct:=(o cJr (o cJr (q (a (a (a bEC IQ) aaw) (v 5)))))
abbrev fhr:=(q (a (a (a acs adG) Et) art))
abbrev coz:=(l (o fhr fg8))
abbrev hcv:=(b 1 (l (q (a (a (a (a bUW aag) Et) aaX) aaG))) (b 2 (l (q (a (a (a (a dfH Vk) (v 5)) aaw) Xy))) d80))
abbrev hcw:=(q (a (a aYE TY) aag))
abbrev coA:=(l (q (a bUW MQ)))
abbrev dfQ:=(a (a (k 1) (v 7)) Gu)
abbrev d8j:=(l (q (a (a (a dfQ DM) (v 5)) (v 0))))
abbrev d9l:=(a bMd (v 2))
abbrev dfR:=(l (q (a (a (a d9l Dj) Et) MQ)))
abbrev blj:=(l (q (a bMO Et)))
abbrev hcx:=(q (a (a (a (a (a (a (k 17) Gu) DM) aaw) (v 7)) Gq) a74))
abbrev fhs:=(a (a (a aYu ahK) axm) cJu)
abbrev fhu:=(q (a (a (a (a (a (a (a fhs Vk) ac6) aYJ) aYK) aaX) IQ) arT))
abbrev cJz:=(q (a (a (a (k 1) agD) (v 7)) a1g))
abbrev a4E:=(l cJz)
abbrev dfS:=(a acs (v 0))
abbrev jV16:=(a (a (a bUW aah) Et) aaX)
abbrev dfT:=(l (q (a MT Gq)))
abbrev hcA:=(a (a (a bEC aah) Et) aaw)
abbrev hcB:=(a (a (a TY Xa) (v 5)) aaX)
abbrev d9m:=(o (q (a Nw (v 9))) aYx)
abbrev fhv:=(q (a (a (a dfQ GR) (v 5)) (v 0)))
abbrev fhw:=(q (a (a (a d9l Gq) Et) MQ))
abbrev hcC:=(q (a (a (a (a (a (a (k 17) Gu) GR) aaw) (v 7)) GE) a74))
abbrev hdX:=(o cJw (q (a (a IQ (v 2)) abO)))
abbrev d9n:=(l (q (a (a (a (v 6) GR) (v 7)) Hk)))
abbrev jV2B:=(a (a (a (a (a (a fhs Xa) ac6) aYJ) aYK) aaX) IQ)
abbrev cJA:=(l (q (a (a (k 7) GR) aDu)))
abbrev bbQ:=(l jVP6)
abbrev fhx:=(q (a d8B bgy))
abbrev fhy:=(q (a dfi aSn))
abbrev d9o:=(a acs TY)
abbrev fhz:=(a (a cH4 GR) (v 5))
abbrev fhA:=(a (a d2N Gq) Et)
abbrev deM:=(o hc7 hc6)
abbrev hd5:=(o (q (a (a (a (a (a (k 6) (v 2)) Dj) Et) tX) aDu)) (q (a (a (a (a (a au6 Gu) DM) (v 5)) (v 8)) aBy)))
abbrev fgA:=(q (a Ib Dp))
abbrev hd6:=(a (a (a (a (k 2) agD) adF) a1g) UR)
abbrev bWa:=(q (a (a (a acs afg) Fd) a72))
abbrev fgB:=(l (o bWa jVfv))
abbrev hd8:=(q (a (a Hk aaX) MT))
abbrev heb:=(b 4 (l (o aYx (q (a (a Nw aaw) Ib)))) (l (q d1m)))
abbrev fgC:=(a (a (a (a bUW aaT) Et) aaX) aaG)
abbrev jV2G:=(a (a (a dfH aa7) (v 5)) aaw)
abbrev fgD:=(q (a (a (k 8) NW) aDu))
abbrev hed:=(q (a (a amf Mb) aBy))
abbrev hee:=(o (q (a Mb Il)) hed)
abbrev d9p:=(l (q (a GE Xa)))
abbrev d9q:=(l (q (a (a (a dfQ Il) (v 5)) (v 0))))
abbrev d9r:=(l (q (a (a (a d9l GE) Et) MQ)))
abbrev fgE:=(q (a b8A adP))
abbrev heg:=(a (a (a (a (a (a fhs aa7) ac6) aYJ) aYK) aaX) IQ)
abbrev heh:=(a (a (a acs (v 3)) (v 5)) (v 7))
abbrev hei:=(o (q (a (a (a (a (a IK (v 5)) (v 9)) (v 2)) Il) Dj)) (q (a (a (a (a (a bMO Et) Dp) Gu) GE) DM)))
abbrev deN:=(m (-32) (v 1))
abbrev hej:=(a (a (a aYt (v 5)) Gu) deN)
abbrev hek:=(a (a (a aJu Et) (v 2)) a74)
abbrev d9s:=(m (-10) (v 1))
abbrev hel:=(o (q (a Nm (v 8))) aMy)
abbrev fgF:=(a (a (a (a d8d Nw) aaw) TY) cJx)
abbrev fgG:=(a (a (a (a bEC aa7) (v 5)) aaw) Xy)
abbrev hen:=(a (a (a UR aaT) Et) aaw)
abbrev heo:=(o (q (a cn8 (v 8))) (q (a dfg tX)))
abbrev fgH:=(b 1 aoH arX)
abbrev hep:=(q (a (a a4A UR) afr))
abbrev fgI:=(q (a (a (a cnx IQ) aaw) (v 5)))
abbrev fgJ:=(o d8X (o cny fgI))
abbrev d9t:=(o cJr (o cJr fgI))
abbrev deO:=(l (q (a (a (a (a TY aah) Et) aaX) aaG)))
abbrev hes:=(l (q (a (a (a (a bEC Xa) (v 5)) aaw) Xy)))
abbrev fhL:=(b 1 deO (b 2 hes fhg))
abbrev het:=(a (a (a (a d3T aaX) agD) (v 7)) a1g)
abbrev coB:=(l (q (a het aac)))
abbrev heu:=(b 5 (b 4 aSj bV7) (b 6 coB dfT))
abbrev fhM:=(q (a cJt aah))
abbrev fhN:=(b 13 bV8 bV9)
abbrev fhO:=(a (a (a (a aJu Gu) GR) aaw) (v 7))
abbrev fhP:=(a (a fhO GE) a74)
abbrev hey:=(a (a (a (a bgh aaw) afg) Fd) a72)
abbrev b8D:=(l (q (a hey TO)))
abbrev fhQ:=(b 1 aT6 aYL)
abbrev hez:=(b 3 (l hep) (b 4 d8W cKq))
abbrev heA:=(a (a (a TY aag) Et) aaX)
abbrev heB:=(q (a (a (a (a (a (a aJu Gu) DM) aaw) (v 7)) Gq) a74))
abbrev fhR:=(l (o (q (a Ib Il)) (q (a bw5 UR))))
abbrev heC:=(q (a (a amf Hk) aBy))
abbrev heD:=(b 5 (l (q (a (a (k 8) Nw) aDu))) (l (o (q (a Hk DM)) heC)))
abbrev fhS:=(a (a (a (a d8d MT) aaw) TY) cJx)
abbrev deP:=(l (q (a b8A adb)))
abbrev heE:=(b 1 d8W (b 2 cKq (l (o d8X (o cny cny)))))
abbrev heF:=(b 3 heE (b 4 (l d9t) (b 5 d8Z coz)))
abbrev fhT:=(b 1 aYL aT6)
abbrev b9v:=(a acs UR)
abbrev heG:=(a (a (a b9v aah) Et) aaw)
abbrev blk:=(l (q (a bV5 MQ)))
abbrev heH:=(a (a (a bgb ahK) axm) cJu)
abbrev heI:=(b 3 heE (b 4 (l d9t) (b 5 dfJ coz)))
abbrev fhU:=(q (a cnj (v 0)))
abbrev heJ:=(o (q (a bDQ MQ)) (q (a b8G Et)))
abbrev heK:=(q (a (a dbo aaX) DM))
abbrev d9u:=(o ffM (q (a bU8 UR)))
abbrev d9v:=(o fgA fhh)
abbrev fhV:=(q (a (a (a d82 Dp) (v 5)) (v 0)))
abbrev fhW:=(q (a (a (a (a (a (a (a heH aac) ac6) aYJ) aYK) aaX) IQ) bqN))
abbrev heL:=(q (a (a amf (v 9)) aBy))
abbrev heM:=(q (a (a (k 8) Dp) aDu))
abbrev heN:=(o (q (a cHU aSn)) (q (a cHV bgy)))
abbrev heO:=(q (a (a a1t UR) aac))
abbrev heP:=(o (q jV1k) (o cJz cJz))
abbrev heQ:=(o jVP6 (o jVP6 (q (a (a (a cnx Dp) aaw) (v 7)))))
abbrev heR:=(q (a (a avA (v 9)) aBy))
abbrev heS:=(b 1 (l (q fhp)) (l (q fgG)))
abbrev fhX:=(l (o (q (a MT (v 8))) bD1))
abbrev fhY:=(q (a (a (a (a (a bMO aaX) agD) (v 7)) a1g) aac))
abbrev fhZ:=(l (o (q (a Nm Dj)) aMy))
abbrev heT:=(q (a (a hdH Ib) a74))
abbrev fh0:=(a (a (a (a (a bV0 aaw) afg) Fd) a72) TO)
abbrev heU:=(o hcY (q (a (a IQ (v 2)) ac2)))
abbrev fh1:=(a (a (a bVc ahK) axm) cJu)
abbrev fh2:=(q (a (a (k 7) Il) aDu))
abbrev deQ:=(m (-3) (v 0))
abbrev deR:=(m 3 (v 0))
abbrev heV:=(a (a (a UR aah) Et) aaw)
abbrev heW:=(b 5 (l (q (a (a (a (a bV5 Xa) (v 5)) aaX) TO))) (l (q (a Hk Dp))))
abbrev d9w:=(l (q (a (a (a (a (a (a (a fh1 Xa) ac6) aYJ) aYK) aaX) IQ) aKT)))
abbrev fh3:=(a (a bbB TY) aah)
abbrev heX:=(a (a (a acs a1t) UR) aac)
abbrev heY:=(a (a (a (a (a (a fh1 aac) ac6) aYJ) aYK) aaX) IQ)
abbrev fh4:=(o (q (a Hk MT)) (q (a cHP UR)))
abbrev heZ:=(q (a (a (k 8) Nm) aDu))
abbrev fh5:=(l (o (q (a Ii GR)) (q (a (a amf Ii) aBy))))
abbrev fh6:=(q (a b8A acS))
abbrev fh7:=(q (a (a avA Gq) aBy))
abbrev he3:=(o (q (a GR aag)) (q (a bga Vk)))
abbrev he4:=(q (a (a Gq aaX) DM))
abbrev d9x:=(l (q (a (a (a (a cJy aah) Et) aaX) aaG)))
abbrev d9y:=(l (q (a (a (a (a cnx Xa) (v 5)) aaw) Xy)))
abbrev deS:=(l (q bVp))
abbrev deT:=(l (q (a d3T Et)))
abbrev deU:=(l (q (a (a (a (k 3) aeU) (v 7)) a1g)))
abbrev d9z:=(a (a (a bkC ahK) axm) cJu)
abbrev d9A:=(l (q (a (a (a (a (a (a (a d9z Xa) ac6) aYJ) aYK) aaX) IQ) aKT)))
abbrev fh8:=(a (a (a (a b9v aaT) Et) aaw) Vk)
abbrev fh9:=(a (a (a (a (a (k 3) TY) aa7) (v 5)) aaX) aag)
abbrev deV:=(l (q (a cJy MQ)))
abbrev he5:=(a (a (a (k 1) (v 6)) Il) (v 7))
abbrev hdM:=(o (q (a dbR bgy)) (q (a dbQ aSn)))
abbrev hdN:=(b 1 (l (q (a Il (v 0)))) (l (o (q (a GE MQ)) (q (a aMz Et)))))
abbrev hdO:=(b 3 (l (q (a (a bw2 aaX) Il))) (l (q (a (a (k 2) Nw) TY))))
abbrev cKr:=(o (q d8n) (q a4B))
abbrev jV23:=(a (a (a (k 2) ae9) (v 5)) ajJ)
abbrev hdQ:=(b 1 fhq (b 2 cKq (l (o (q hcn) (o (q jV23) (q jV23))))))
abbrev jV25:=(o fhr (o fhr (q hcS)))
abbrev hdT:=(a (a (a acp adG) Et) art)
abbrev d9B:=(a (a (a bDW ahK) axm) cJu)
abbrev b9w:=(q (a (a (a (k 2) agD) (v 7)) a1g))
abbrev hdU:=(a (a (a (a (a (a d9B aa7) ac6) aYJ) aYK) aaX) IQ)
abbrev fia:=(o (q cn8) (q dfg))
abbrev hdV:=(o (q (a Il aah)) (q (a aMz Xa)))
abbrev hdW:=(a (a (a (a (a (a d9B Vk) ac6) aYJ) aYK) aaX) IQ)
abbrev jV3A:=(o (q (a aV4 (v 0))) (q (a (v 2) MQ)))
abbrev hfo:=(a (a (a d9l (v 9)) Et) MQ)
abbrev jV3C:=(a (a (a (a (a (a d9B aac) ac6) aYJ) aYK) aaX) IQ)
abbrev hfq:=(o (q (a tX Dj)) (q (a aBz DM)))
abbrev hfs:=(q (a (a (a Im agr) tX) MB))
abbrev jV3F:=(q (a (a (a LY alG) (v 8)) MI))
abbrev hfu:=(q (a (a Mr LH) (v 3)))
abbrev hfw:=(q (a (a Nn Nj) IK))
abbrev fic:=(o (q (a (a Nn abW) Gu)) hfw)
abbrev hfx:=(a (a (a KU Ri) Dj) (v 8))
abbrev fid:=(l (o aAC (q (a (a (a Oa Oe) DM) tX))))
abbrev dfU:=(l (q (a bbB aah)))
abbrev fie:=(a (a a1q VZ) aaT)
abbrev d9C:=(l (q (a a1r abO)))
abbrev d9D:=(l (q (a (v 8) adb)))
abbrev coC:=(l (q (a aSc ac2)))
abbrev fif:=(q (a (a b8j aoT) Rc))
abbrev hfz:=(q (a (a Oe Ni) adV))
abbrev fig:=(q (a de7 afw))
abbrev fih:=(q (a OK auE))
abbrev fii:=(a (a hnZ Ii) (v 1))
abbrev fij:=(l (o ax2 (q (a dbj ajU))))
abbrev fik:=(q (a (a (a (a d2A Mw) abD) (v 8)) (v 2)))
abbrev fil:=(q (a (a (a (a (a Fd Lr) KG) VZ) tX) Gu))
abbrev hfA:=(b 48 (b 47 aEz aH6) (b 49 aGY (b 50 aAB b8v)))
abbrev fim:=(a (a (a (a (a Mw VZ) (v 7)) (v 5)) Xa) Sj)
abbrev fio:=(q (a acT LQ))
abbrev hfB:=(a (a (a PZ Mw) (v 8)) (v 2))
abbrev hfC:=(q (a (a (a (a (a Ly OG) afw) (v 3)) tX) UR))
abbrev dfV:=(m (-3) Oe)
abbrev hfD:=(o (q (a LY (v 8))) ddS)
abbrev hfE:=(a (a (a bDV agr) tX) MB)
abbrev hfF:=(o (q (a b8d a1p)) (q (a (a (a b8p alG) (v 8)) MI)))
abbrev hfG:=(a (a (a (a (a (a d7k (v 9)) aqA) adb) aFR) Tx) a7Q)
abbrev hfH:=(o (q (a aSe Ii)) (q (a KU Nm)))
abbrev fip:=(q (a aaG Hk))
abbrev hfI:=(o (q (a Mw (v 4))) (q bVo))
abbrev hfJ:=(a (a (a Ly GR) aeX) KL)
abbrev hfK:=(q (a (a Im MI) aac))
abbrev hfL:=(q (a (a LY MB) TO))
abbrev fiq:=(q (a OG OI))
abbrev bWb:=(m (-8) KG)
abbrev dfW:=(a Ii af4)
abbrev coD:=(l (q (a (v 8) acT)))
abbrev fir:=(q (a aSc abO))
abbrev fis:=(a (a Sj aac) MQ)
abbrev hfM:=(q (a (a Tx TO) (v 0)))
abbrev b9x:=(m 9 (v 9))
abbrev hfN:=(a (a (a (k 9) a1p) af7) abD)
abbrev hfO:=(a (a (a af8 apB) Gq) (v 9))
abbrev hfP:=(a (a (a ai8 alU) GR) Dp)
abbrev hfQ:=(o (q (a ai9 (v 9))) (q (a ai9 alT)))
abbrev hfR:=(q (a (a (v 1) Dj) acT))
abbrev fiu:=(q (a aFV azL))
abbrev fiv:=(q (a aFV bWb))
abbrev bll:=(m (-1) ayU)
abbrev cKs:=(m (-2) aDs)
abbrev hfS:=(o bVT (q (a aes aqB)))
abbrev hfT:=(a (a (a akc Ly) a4D) aoF)
abbrev hfU:=(a (a (a (k 3) aqB) (v 4)) aDs)
abbrev hfW:=(q (a (a dbY Dp) ajT))
abbrev coE:=(m (-2) ayU)
abbrev hfX:=(q (a (a alV Vk) MQ))
abbrev hfY:=(q (a (a arW aag) (v 0)))
abbrev hfZ:=(q (a (a afR (v 9)) aeU))
abbrev hf3:=(a (a (a arW O3) (v 9)) (v 3))
abbrev hf4:=(q (a (a (k 1) apA) anE))
abbrev d9E:=(a O3 ayU)
abbrev dfX:=(m 2 aDs)
abbrev hf5:=(q (a (a akc a4D) IK))
abbrev d9F:=(m (-7) Rc)
abbrev dfY:=(a acs Oe)
abbrev hf6:=(a (a (a arW PZ) (v 9)) (v 3))
abbrev hf7:=(a (a (a afq Ri) TO) ag2)
abbrev jV3o:=(a (a (a afr Oe) aac) ahK)
abbrev hf9:=(a (a (a PZ ayU) (v 8)) (v 6))
abbrev hgc:=(q (a (a d7k af7) OK))
abbrev hgf:=(q (a (a bMe ai6) La))
abbrev jV3s:=(a (a (a anD Oa) (v 9)) (v 3))
abbrev b9y:=(m (-2) aCn)
abbrev hgi:=(a (a (a ai9 PZ) (v 9)) (v 3))
abbrev hgj:=(a (a (a PZ apR) (v 8)) (v 6))
abbrev hgk:=(o bVT (q (a aes aaW)))
abbrev hgl:=(a (a (a LY alT) (v 6)) (v 4))
abbrev d9G:=(m (-16) (v 9))
abbrev fiw:=(q (a aEC d9G))
abbrev jVYF:=(l (q (a cn4 (m 16 (v 9)))))
abbrev hgm:=(q (a (a (k 3) Nm) aH9))
abbrev df0:=(l (q (a d9G (v 2))))
abbrev fiy:=(o (q aYE) (q (v 5)))
abbrev fiz:=(l (o (q (a aEH (m 16 (v 9)))) (q (a bME d9G))))
abbrev d9H:=(o (q (a IQ aah)) (q (a aWc Xa)))
abbrev hgo:=(o (q (a aka MI)) (q (a (k 4) MB)))
abbrev jV3z:=(o ddC (q (a (a Kw OI) MB)))
abbrev he6:=(a (a (a La OI) (v 8)) (v 6))
abbrev he7:=(a (a (a OK Me) tX) IQ)
abbrev he9:=(q (a (a Mr Sj) (v 4)))
abbrev hfd:=(q (a (a Nn Tx) Ly))
abbrev hff:=(q (a (a OH Ni) bVj))
abbrev hfg:=(q (a (a US Lr) bkV))
abbrev fiA:=(q (a Mb aKT))
abbrev hfh:=(q (a (a ddG an4) LQ))
abbrev fiB:=(q (a MI aoU))
abbrev fiC:=(a (a KU ac6) MQ)
abbrev hfi:=(o (q (a (a Me MI) tX)) (q (a (a (a Me MI) IQ) adG)))
abbrev hfj:=(q (a (a (a (a (a Oa Nm) (v 6)) (v 4)) GE) (v 3)))
abbrev hfk:=(o aCj (q (a a4m OH)))
abbrev hgE:=(o (q (a aSe abO)) (o (q (a bbK acT)) ffh))
abbrev hgF:=(o (q (a b9r aV7)) (q (a ddI axk)))
abbrev fiD:=(q (a NW aH9))
abbrev hgG:=(a (a (a (a (a (a d7X OG) (v 7)) Oa) Xa) Mo) afg)
abbrev hgH:=(o (q (a Oa abO)) (q (a bbK acT)))
abbrev hgI:=(o (q (a a4i Xy)) (q (a MB aaG)))
abbrev d9I:=(a Me an6)
abbrev fiE:=(q (a d9I aaW))
abbrev d9J:=(a OI ams)
abbrev fhB:=(l (o aFQ (q (a d9J acN))))
abbrev fhC:=(a (a O3 aaW) PZ)
abbrev fhD:=(a (a LQ acN) OG)
abbrev fhE:=(q (a bgo af7))
abbrev hgJ:=(q (a (a (a Sj an6) tX) OH))
abbrev hgK:=(q (a (a (a Tx ams) (v 8)) US))
abbrev hgL:=(o (q (a SG (v 8))) (q d1U))
abbrev hgM:=(q (a (a VZ abR) dcm))
abbrev hgN:=(q (a (a abD aaS) ddi))
abbrev hgO:=(q (a (a abD MQ) ahK))
abbrev cKt:=(a KL aiC)
abbrev d9K:=(a bgg ajI)
abbrev fhF:=(q (a a1q alG))
abbrev d9L:=(a (v 8) OH)
abbrev d9M:=(l (q (a (a d9L aSm) afR)))
abbrev d9N:=(a tX US)
abbrev d9O:=(l (q (a (a d9N aId) aco)))
abbrev d9P:=(l (q (a (a aaW abW) af4)))
abbrev d9Q:=(l (q (a d31 ahL)))
abbrev d9R:=(l (q (a PZ a4h)))
abbrev d9S:=(l (q (a Ni Me)))
abbrev df1:=(l (q (a (a aaZ aac) MQ)))
abbrev b9z:=(l (q (a a7z ajV)))
abbrev hgP:=(o (q (a db8 GR)) (q (a (a db8 tX) UR)))
abbrev hgQ:=(a (a (a abW Kp) (v 8)) (v 2))
abbrev fhG:=(a (a hgQ Im) (v 1))
abbrev d9T:=(l (q (a abR Rc)))
abbrev d9U:=(l (q (a bxi ag2)))
abbrev hgR:=(o aYy (q (a bVH VZ)))
abbrev hgS:=(q (a (a Ni aaT) (v 0)))
abbrev df2:=(l (q (a (v 3) KU)))
abbrev coF:=(l (q (a (a (a agD Oa) Xy) ahj)))
abbrev coG:=(l (q (a (a (a afg KU) aaG) anC)))
abbrev fhH:=(a (a (a (a (a afq abW) af4) Lr) Xy) ahj)
abbrev d9V:=(l (q (a (a (a (a (a afr aaZ) ahL) Ni) aaG) anC)))
abbrev d9W:=(l (q (a (a (a (a (a (v 4) abW) af4) IK) (v 8)) TY)))
abbrev d9X:=(l (q (a (a (a (a (a Ly aaZ) ahL) (v 3)) tX) UR)))
abbrev d9Y:=(l (q (a (a (a (a (a (v 7) abW) Kp) aiC) (v 8)) (v 2))))
abbrev fhI:=(a (a (a (a (a Fd aaZ) KL) acr) tX) Gu)
abbrev d9Z:=(l (q (a aco MQ)))
abbrev df3:=(l (q (a afR (v 0))))
abbrev d90:=(l (q (a (a Ni axi) abW)))
abbrev df4:=(l (q (a acr aes)))
abbrev d91:=(l (q (a aiC aca)))
abbrev df5:=(m (-20) Vz)
abbrev hgT:=(a (a (a cmF df5) Xy) aJs)
abbrev df6:=(a Kp acr)
abbrev d92:=(a df6 (v 7))
abbrev hgU:=(a (a (a (a (a (m 9 KU) Ni) (m (-10) Vz)) tX) ap5) abW)
abbrev hgV:=(a (a (a bxA Ni) (m (-8) Vz)) aaG)
abbrev d93:=(a (a (a bbJ aqA) abE) bbP)
abbrev hgW:=(a (a (a an4 aqA) Vz) aaG)
abbrev jV4T:=(q (a (a KU TO) (v 3)))
abbrev jV4U:=(a (a (a (a (a (m 118 KU) (m (-74) Lr)) (m 20 (v 8))) (m (-54) aaZ)) (m 1888 acr)) (m 19 abd))
abbrev hgZ:=(a (a (a jVY5 TO) aSm) (v 8))
abbrev hg3:=(q (a (a VZ Mr) (v 3)))
abbrev hg4:=(q (a (a abD aes) Gu))
abbrev hg5:=(q (a (a abD Nn) IK))
abbrev d94:=(l (q (a (a abW TO) (v 0))))
abbrev fhJ:=(q (a aaS ahj))
abbrev hg6:=(o (q (a (k 7) GR)) (q (a amf Gq)))
abbrev df7:=(a US aco)
abbrev hg7:=(a (a (a bk3 abW) Ib) US)
abbrev d95:=(a acp Oe)
abbrev df8:=(l (q (a aMB aeX)))
abbrev df9:=(a OK abd)
abbrev d96:=(a aKO afw)
abbrev hg8:=(o (q (a aQz GR)) (q (a aV2 Gq)))
abbrev hg9:=(q (a (a KU aes) axg))
abbrev fhK:=(a (a aaS aac) MQ)
abbrev fiF:=(q (a a7z aoT))
abbrev fiG:=(a (a (a agD OI) Xy) ahj)
abbrev fiH:=(a (a (a afg Me) aaG) anC)
abbrev hha:=(a (a (a (k 9) bk2) asn) acN)
abbrev hhb:=(b 1 (l (q (a aYG Vk))) (l (q (a SG aag))))
abbrev fiI:=(a (a aMB MI) ajI)
abbrev fiJ:=(q (a aQv aWd))
abbrev fiK:=(q (a d2M a1p))
abbrev fiL:=(q (a La af7))
abbrev fiM:=(q (a bw1 ai6))
abbrev d97:=(l (q dfW))
abbrev d98:=(l (q (a aMB ahL)))
abbrev fiN:=(q (a Hk ajz))
abbrev fiO:=(q (a aKO ajV))
abbrev d99:=(a Mb arS)
abbrev fiP:=(q (a bgg atd))
abbrev hhc:=(a (a (a agD Ri) Xy) ahj)
abbrev hhd:=(a (a (a afg Oe) aaG) anC)
abbrev hhe:=(o (q (a (a (a Ii MB) agC) Lr)) (q (a (a (a bVo La) af7) Lr)))
abbrev hhf:=(q (a (a dfW Mb) Lr))
abbrev eaa:=(a (a (a bVo Hk) ajz) Lr)
abbrev hhg:=(q (a (a d99 Ii) Lr))
abbrev jV4k:=(o (q (a bkL Mr)) (q (a LH Nn)))
abbrev hhj:=(o (q (a Nw ajV)) (q (a bby ajz)))
abbrev fiQ:=(o (q (a (k 8) DM)) (q (a avA Dj)))
abbrev hhk:=(o (q (a (a (a (a aV4 (v 3)) Ib) a1p) LY)) (q (a (a (a aQv MT) aWd) Im)))
abbrev hhl:=(o (q (a aUa LY)) (q (a MT Im)))
abbrev hhm:=(q (a (a Sj axk) aca))
abbrev hhn:=(q (a (a Tx auE) aes))
abbrev hhp:=(o (q (a VZ DM)) (q (a d4u Oe)))
abbrev hhq:=(a (a (a abW aca) DM) tX)
abbrev hhr:=(a (a (a aaS axk) tX) OG)
abbrev jV4t:=(a (a (a abR auE) (v 8)) PZ)
abbrev jV4u:=(o (q (a abE (v 8))) (q d4y))
abbrev d9b:=(a KU ai8)
abbrev d9c:=(a (a Hk LH) aeW)
abbrev hhu:=(q (a (a aKO Nj) aeX))
abbrev d9d:=(a (a (v 8) OG) a1s)
abbrev hhv:=(q (a (a (a tX PZ) aWj) ajk))
abbrev hhw:=(q (a (a abd aac) MQ))
abbrev hhx:=(o (q (a (a aca Ri) DM)) (q (a (a (a aca Ri) tX) UR)))
abbrev hhy:=(q (a (a abD (v 8)) TY))
abbrev fiR:=(a (a adK Oa) (v 8))
abbrev hgq:=(q (a (a (a (a (a afq adK) aoF) LQ) Xy) ahj))
abbrev hgu:=(q (a (a (a (a (a afr abd) an4) O3) aaG) anC))
abbrev hgw:=(q (a (a (a (a (a (v 4) adK) aoF) IK) (v 8)) TY))
abbrev hgx:=(q (a (a (a (a (a Ly abd) an4) (v 3)) tX) UR))
abbrev hgy:=(q (a (a (a (a (a (v 7) adK) Oa) ai8) (v 8)) (v 2)))
abbrev hgz:=(q (a (a O3 aEy) adK))
abbrev hgA:=(q (a (a LQ a7W) abd))
abbrev hgB:=(a (a (a Rm atR) LQ) acr)
abbrev hgC:=(a (a (a aj9 PZ) (v 8)) (v 2))
abbrev hgD:=(q (a (a (a cmy Ib) af4) KU))
abbrev dga:=(l (q (a (v 4) adb)))
abbrev d9e:=(l (q (a (v 7) acS)))
abbrev dgb:=(a Ii aeW)
abbrev d9f:=(l (q (a Et abO)))
abbrev d9g:=(l (q (a Ly ac2)))
abbrev d9h:=(l (q (a Fd ab5)))
abbrev hhz:=(o (q (a aka Nj)) (q (a (k 4) LH)))
abbrev fiS:=(l (o (q (a aQB MT)) (q (a a4l Ib))))
abbrev fiT:=(l (q (a bgc Vk)))
abbrev jVYS:=(l (q (a PZ aag)))
abbrev hhA:=(b 1 fiT (b 2 jVYS aBA))
abbrev fiU:=(q (a aQv azL))
abbrev fiV:=(q (a aKO afQ))
abbrev fiW:=(q (a Ii agC))
abbrev fiX:=(q (a aMB ajI))
abbrev fiY:=(q (a Vk KU))
abbrev fiZ:=(q (a aV0 au5))
abbrev fi0:=(q (a (a Hk aeA) Im))
abbrev fi1:=(o (q (a (a aeW Im) Hk)) (q (a (a agC Im) Hk)))
abbrev hhB:=(a (a (a (m 23 KU) (m (-17) Lr)) (m 14 (v 8))) (m 90 (v 9)))
abbrev hhC:=(o (q (a ahM MI)) (q (a (k 3) MB)))
abbrev hhD:=(o (q (a acs MU)) cnR)
abbrev fi2:=(l (o (q (a Nm ajI)) (q (a bqF agC))))
abbrev hhE:=(o (q (a bkN afQ)) (q (a Hk aeA)))
abbrev hhF:=(o (q (a acs OK)) (q a7J))
abbrev fi3:=(l (o (q (a bf7 aag)) (q (a OG Vk))))
abbrev fi4:=(l (o (q (a (k 5) Nm)) (q (a an5 Ii))))
abbrev hhG:=(o (q (a (k 21) Fd)) (q (a bw3 (v 7))))
abbrev hhH:=(o (q (a (a amf Il) KL)) (q (a (a (k 7) GE) Kp)))
abbrev fi5:=(q (a aKR Kw))
abbrev fi6:=(q (a aKQ MU))
abbrev fi7:=(q (a aQz MU))
abbrev fi8:=(q (a aV2 Kw))
abbrev hhI:=(o (q (a aQB MU)) (q (a a4l Kw)))
abbrev hhJ:=(o (q (a (k 28) MU)) (q (a bVc Kw)))
abbrev hhK:=(o (q (a (k 30) MU)) (q (a bDW Kw)))
abbrev jV5M:=(o aFQ (q (a d9J abW)))
abbrev d9i:=(l (q (a O3 Dj)))
abbrev hhM:=(q (a (a O3 aaZ) PZ))
abbrev hhN:=(q (a (a LQ abW) OG))
abbrev hhO:=(a (a (a Oe abW) Dj) (v 8))
abbrev hhP:=(a (a (a Ri aaZ) DM) tX)
abbrev hhQ:=(q (a (a KL acN) aa7))
abbrev hhR:=(q (a (a bD2 aaW) ayQ))
abbrev hhS:=(q (a (a d9L aEI) abE))
abbrev hhT:=(b 32 (l (q (a (a d9N aBx) Vz))) (b 33 (l (q (a (a aaZ SG) af4))) (l (q (a (a abW Rc) ahL)))))
abbrev fi9:=(a (a Rc aac) MQ)
abbrev fja:=(a (a SG TO) (v 0))
abbrev hhU:=(q (a (a (a (a (a SG Kp) (v 8)) (v 2)) La) (v 1)))
abbrev hhV:=(a (a (a (a afq SG) af4) Lr) Xy)
abbrev hhW:=(b 56 (l (q (a (a (a (a (a afr Rc) ahL) Ni) aaG) anC))) (l (q (a (a (a (a (a (v 4) SG) af4) IK) (v 8)) TY))))
abbrev jV5Y:=(b 58 (l (q (a (a (a (a (a Ly Rc) ahL) (v 3)) tX) UR))) (b 59 (l (q (a (a (a (a (a (v 7) SG) Kp) acN) (v 8)) (v 2)))) (l (q (a (a (a (a (a Fd Rc) KL) aaW) tX) Gu)))))
abbrev hhY:=(q (a (a Ni aFS) SG))
abbrev hhZ:=(q (a (a Kp aaW) aaT))
abbrev hia:=(o (q (a (k 44) Et)) (q (a (k (-45)) (v 5))))
abbrev hib:=(q (a (a bqM aaW) ayQ))
abbrev hic:=(q (a (a bD5 acN) axg))
abbrev hif:=(o (q (a (k 33) MT)) (q (a cmY Ib)))
abbrev hig:=(q (a (a a7C aaW) ayQ))
abbrev hih:=(q (a (a bVb acN) axg))
abbrev fjb:=(q (a bqP KU))
abbrev fjc:=(q (a daF Me))
abbrev fjd:=(a (a cnT (v 8)) TY)
abbrev fje:=(q (a bq6 KU))
abbrev fjf:=(q (a bgg alG))
abbrev fjg:=(q (a Et adr))
abbrev hii:=(a (a (a (a MI KG) Hk) agr) af6)
abbrev d9j:=(a Lr Xa)
abbrev fjh:=(q (a d9j MQ))
abbrev fji:=(q (a (a Ni aah) (v 0)))
abbrev fjj:=(q (a Fd afQ))
abbrev hik:=(a (a (a cKp Hk) agC) aco)
abbrev hil:=(a (a (a Ri aaW) DM) tX)
abbrev him:=(a (a (a acs Sj) an6) tX)
abbrev hio:=(o (q (a (a (k 3) Tx) bkS)) (q (a (a (a dfz ams) (v 8)) US)))
abbrev hip:=(o (q (a (a (k 3) SG) (v 8))) (q d1U))
abbrev hiq:=(b 20 (l (q d9j)) (b 21 (l (q (a bqW aah))) bVn))
abbrev d9k:=(l (q (a aQv adb)))
abbrev dgd:=(l (q (a aV0 ac2)))
abbrev his:=(q (a (a dgb Mb) abd))
abbrev eab:=(a (a (a cHT Ib) agC) abd)
abbrev hiu:=(q (a (a (a Mb agr) Ii) abd))
abbrev hiw:=(q (a (a (a (k 1) (v 5)) NW) ac6))
abbrev hiy:=(q (a (a Et Mb) adF))
abbrev hiz:=(q (a (a Im afr) MQ))
abbrev hiB:=(q (a (a LY afq) (v 0)))
abbrev hiC:=(q (a (a (a (a (a ae9 LY) Xa) Ii) agD) alS))
abbrev hiD:=(q (a (a (a (a (a adG Im) aah) Nm) afg) au7))
abbrev hiE:=(q (a (a Nm ajV) LY))
abbrev hiF:=(o awc (q (a d59 Im)))
abbrev hiG:=(a (a (a bkN Mr) (v 5)) arT)
end ProximityPrize.SubmissionBinaryLower.uhf

namespace ProximityPrize.SubmissionBinaryLower.CV
section
local infixl:75 " >>>ₙ " => Nat.shiftRight
local infixl:75 " <<<ₙ " => Nat.shiftLeft
local infixl:70 " %ₙ " => Nat.mod
local infixl:65 " +ₙ " => Nat.add
end
end ProximityPrize.SubmissionBinaryLower.CV

namespace ProximityPrize.SubmissionBinaryLower.uhf
