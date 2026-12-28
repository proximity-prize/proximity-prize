import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.FQ
inductive E where
  | v:Nat->E
  | k:Int->E
  | add:E->E->E
  | sub:E->E->E
  | mul:Int->E->E
  | mulr:E->Int->E
  | neg:E->E
inductive R where
  | le:E->E->R
  | lt:E->E->R
  | ge:E->E->R
  | gt:E->E->R
  | eq:E->E->R
noncomputable def get (l:List Int):Nat->Int:=
 @List.rec Int (fun _ => Nat->Int) (fun _ => 0)
  (fun x _ ih i => @Nat.casesOn (fun _ => Int) i x (fun j => ih j)) l
noncomputable def den (env:List Int) (e:E):Int:=
 @E.rec (fun _ => Int) (fun i => get env i) (fun c => c) (fun _ _ x y => x+y)
  (fun _ _ x y => x - y) (fun c _ x => c*x) (fun _ c x => x*c) (fun _ x => -x) e
noncomputable def rden (env:List Int) (r:R):Prop:=
 @R.casesOn (fun _ => Prop) r (fun a b => den env a<=den env b) (fun a b => den env a < den env b)
  (fun a b => den env a>=den env b) (fun a b => den env a > den env b)
  (fun a b => den env a=den env b)
@[reducible] noncomputable def All (env:List Int) (rs:List R):Prop:=
 @List.rec R (fun _ => Prop) True (fun r _ ih => rden env r/\ih) rs
noncomputable def nrm (e:E):Nat:=
 @E.rec (fun _ => Nat) (fun _ => 1) (fun c => c.natAbs) (fun _ _ x y => Nat.add x y)
  (fun _ _ x y => Nat.add x y) (fun c _ x => Nat.mul c.natAbs x) (fun _ c x => Nat.mul c.natAbs x)
  (fun _ x => x) e
noncomputable def ev (env:List Int) (e:E):Int:=
 @E.rec (fun _ => Int) (fun i => get env i) (fun c => c) (fun _ _ x y => Int.add x y)
  (fun _ _ x y => Int.sub x y) (fun c _ x => Int.mul c x) (fun _ c x => Int.mul x c)
  (fun _ x => Int.neg x) e
noncomputable def val (env:List Int) (r:R):Int:=
 @R.casesOn (fun _ => Int) r (fun a b => Int.sub (ev env b) (ev env a))
  (fun a b => Int.sub (Int.sub (ev env b) (ev env a)) 1)
  (fun a b => Int.sub (ev env a) (ev env b))
  (fun a b => Int.sub (Int.sub (ev env a) (ev env b)) 1)
  (fun a b => Int.sub (ev env b) (ev env a))
noncomputable def rn (r:R):Nat:=
 @R.casesOn (fun _ => Nat) r (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1)
  (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1)
  (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1) (fun a b => Nat.add (Nat.add (nrm a) (nrm b)) 1)
noncomputable def zkB (r:R):Bool:=
 @R.casesOn (fun _ => Bool) r (fun _ _ => false) (fun _ _ => false) (fun _ _ => false)
  (fun _ _ => false) (fun _ _ => true)
noncomputable def run (env:List Int) (rs:List R):List Int->Int × Nat × Bool:=
 @List.rec R (fun _ => List Int->Int × Nat × Bool) (fun _ => (0,0,true))
  (fun r _ ih ws => @List.casesOn Int (fun _ => Int × Nat × Bool) ws (0,0,true)
   (fun w ws' => @Prod.casesOn Int (Nat × Bool) (fun _ => Int × Nat × Bool) (ih ws')
    (fun v mo => @Prod.casesOn Nat Bool (fun _ => Int × Nat × Bool) mo
     (fun m ok => (Int.add v (Int.mul w (val env r)),Nat.add m (Nat.mul w.natAbs (rn r)),
      (zkB r || decide (0<=w)) && ok))))) rs
noncomputable def zkp (B:Int):Int->List Int->Bool:=
 fun p l => @List.rec Int (fun _ => Int->Bool) (fun _ => true)
  (fun x _ ih p => decide (x=p) && ih (Int.mul p B)) l p
noncomputable def fin (B:Int) (t:Int × Nat × Bool):Bool:=
 @Prod.casesOn Int (Nat × Bool) (fun _ => Bool) t (fun v mo =>
  @Prod.casesOn Nat Bool (fun _ => Bool) mo (fun m ok =>
   ok && decide (v < 0) && decide (Int.neg v<=(m:Int)) && decide (2*(m:Int) < B)))
noncomputable def YKH (envB:List Int) (B:Int) (rs:List R) (ws:List Int):Bool:=
 zkp B B envB && fin B (run envB rs ws)
section Sound
theorem get_nil (i:Nat):get [] i=0:=rfl
theorem zkI (x:Int) (l:List Int):get (x :: l) 0=x:=rfl
theorem zkJ (x:Int) (l:List Int) (i:Nat):get (x :: l) (i+1)=get l i:=rfl
variable (env:List Int)
theorem den_v (i:Nat):den env (.v i)=get env i:=rfl
theorem den_k (c:Int):den env (.k c)=c:=rfl
theorem den_add (a b:E):den env (.add a b)=den env a+den env b:=rfl
theorem den_sub (a b:E):den env (.sub a b)=den env a - den env b:=rfl
theorem den_mul (c:Int) (a:E):den env (.mul c a)=c*den env a:=rfl
theorem den_mulr (a:E) (c:Int):den env (.mulr a c)=den env a*c:=rfl
theorem den_neg (a:E):den env (.neg a) = -den env a:=rfl
theorem isub (a b:Int):Int.sub a b=a - b:=rfl
theorem ev_eq_den:∀ e:E,ev env e=den env e
  | .v i => rfl
  | .k c => rfl
  | .add a b => by
    show Int.add (ev env a) (ev env b)=den env a+den env b
    rw [ev_eq_den a,ev_eq_den b];rfl
  | .sub a b => by
    show Int.sub (ev env a) (ev env b)=den env a - den env b
    rw [ev_eq_den a,ev_eq_den b];rfl
  | .mul c a => by
    show Int.mul c (ev env a)=c*den env a
    rw [ev_eq_den a];rfl
  | .mulr a c => by
    show Int.mul (ev env a) c=den env a*c
    rw [ev_eq_den a];rfl
  | .neg a => by
    show Int.neg (ev env a) = -den env a
    rw [ev_eq_den a];rfl
theorem nrm_v (i:Nat):nrm (.v i)=1:=rfl
theorem nrm_k (c:Int):nrm (.k c)=c.natAbs:=rfl
theorem nrm_add (a b:E):nrm (.add a b)=nrm a+nrm b:=rfl
theorem nrm_sub (a b:E):nrm (.sub a b)=nrm a+nrm b:=rfl
theorem nrm_mul (c:Int) (a:E):nrm (.mul c a)=c.natAbs*nrm a:=rfl
theorem nrm_mulr (a:E) (c:Int):nrm (.mulr a c)=c.natAbs*nrm a:=rfl
theorem nrm_neg (a:E):nrm (.neg a)=nrm a:=rfl
def dot:List Int->List Int->Int
  | x :: xs,e :: es => x*e+dot xs es
  | _,_ => 0
def zkm:List Int->List Int->List Int
  | [],ys => ys
  | x :: xs,[] => x :: xs
  | x :: xs,y :: ys => (x+y) :: zkm xs ys
def zkj (c:Int):List Int->List Int
  | [] => []
  | x :: xs => c*x :: zkj c xs
def zkn:Nat->List Int
  | 0 => [1]
  | n+1 => 0 :: zkn n
theorem zki:∀ (xs ys env:List Int),dot (zkm xs ys) env=dot xs env+dot ys env
  | [],ys,env => by simp [zkm,dot]
  | x :: xs,[],env => by cases env <;> simp [zkm,dot]
  | x :: xs,y :: ys,[] => by simp [zkm,dot]
  | x :: xs,y :: ys,e :: es => by
    simp only [zkm,dot,zki xs ys es];ring
theorem zkg (c:Int):∀ (xs env:List Int),dot (zkj c xs) env=c*dot xs env
  | [],env => by simp [zkj,dot]
  | x :: xs,[] => by simp [zkj,dot]
  | x :: xs,e :: es => by simp only [zkj,dot,zkg c xs es];ring
theorem zkD:∀ (i:Nat) (env:List Int),dot (zkn i) env=get env i
  | 0,[] => rfl
  | 0,e :: es => by simp [zkn,dot,zkI]
  | n+1,[] => by simp [zkn,dot,get_nil]
  | n+1,e :: es => by simp [zkn,dot,zkJ,zkD n es]
def lin:E->List Int
  | .v i => zkn (i+1)
  | .k c => [c]
  | .add a b => zkm (lin a) (lin b)
  | .sub a b => zkm (lin a) (zkj (-1) (lin b))
  | .mul c a => zkj c (lin a)
  | .mulr a c => zkj c (lin a)
  | .neg a => zkj (-1) (lin a)
theorem den_eq_lin:∀ a:E,den env a=dot (lin a) (1 :: env)
  | .v i => by
    rw [den_v,lin,zkD];rfl
  | .k c => by simp [den_k,lin,dot]
  | .add a b => by rw [den_add,lin,zki,den_eq_lin a,den_eq_lin b]
  | .sub a b => by
    rw [den_sub,lin,zki,zkg,den_eq_lin a,den_eq_lin b];ring
  | .mul c a => by rw [den_mul,lin,zkg,den_eq_lin a]
  | .mulr a c => by rw [den_mulr,lin,zkg,den_eq_lin a];ring
  | .neg a => by rw [den_neg,lin,zkg,den_eq_lin a];ring
def bnd (M:Nat) (xs:List Int):Prop:= ∀ x ∈ xs,x.natAbs<=M
theorem bnd_nil (M:Nat):bnd M []:=by simp [bnd]
theorem bnd_cons {M:Nat} {x:Int} {xs:List Int}:bnd M (x :: xs) ↔ x.natAbs<=M/\bnd M xs:=by
 simp [bnd]
theorem bnd_mono {M N:Nat} {xs:List Int} (h:M<=N) (hx:bnd M xs):bnd N xs:=
 fun x hx' => le_trans (hx x hx') h
theorem zkk {M N:Nat}:∀ {xs ys:List Int},bnd M xs->bnd N ys->bnd (M+N) (zkm xs ys)
  | [],ys,_,hy => bnd_mono (by omega) hy
  | x :: xs,[],hx,_ => bnd_mono (by omega) hx
  | x :: xs,y :: ys,hx,hy => by
    rw [bnd_cons] at hx hy
    rw [zkm,bnd_cons]
    exact ⟨le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx.1 hy.1),zkk hx.2 hy.2⟩
theorem zkh {M:Nat} (c:Int):∀ {xs:List Int},bnd M xs->bnd (c.natAbs*M) (zkj c xs)
  | [],_ => bnd_nil _
  | x :: xs,hx => by
    rw [bnd_cons] at hx
    rw [zkj,bnd_cons,Int.natAbs_mul]
    exact ⟨Nat.mul_le_mul_left _ hx.1,zkh c hx.2⟩
theorem zkq:∀ i:Nat,bnd 1 (zkn i)
  | 0 => by simp [bnd,zkn]
  | n+1 => by rw [zkn,bnd_cons];exact ⟨by simp,zkq n⟩
theorem bnd_lin:∀ a:E,bnd (nrm a) (lin a)
  | .v i => by rw [nrm_v,lin];exact zkq _
  | .k c => by rw [nrm_k,lin,bnd_cons];exact ⟨le_refl _,bnd_nil _⟩
  | .add a b => by rw [nrm_add,lin];exact zkk (bnd_lin a) (bnd_lin b)
  | .sub a b => by
    rw [nrm_sub,lin]
    have:=zkk (bnd_lin a) (zkh (-1) (bnd_lin b))
    simpa using this
  | .mul c a => by rw [nrm_mul,lin];exact zkh c (bnd_lin a)
  | .mulr a c => by rw [nrm_mulr,lin];exact zkh c (bnd_lin a)
  | .neg a => by
    rw [nrm_neg,lin]
    have:=zkh (-1) (bnd_lin a)
    simpa using this
def nfL:R->List Int
  | .le a b => zkm (lin b) (zkj (-1) (lin a))
  | .lt a b => zkm (zkm (lin b) (zkj (-1) (lin a))) [-1]
  | .ge a b => zkm (lin a) (zkj (-1) (lin b))
  | .gt a b => zkm (zkm (lin a) (zkj (-1) (lin b))) [-1]
  | .eq a b => zkm (lin b) (zkj (-1) (lin a))
theorem zku:dot [-1] (1 :: env) = -1:=by simp [dot]
theorem val_eq (r:R):val env r=dot (nfL r) (1 :: env):=by
  cases r with
  | le a b =>
    show Int.sub (ev env b) (ev env a)=_
    rw [isub,nfL,zki,zkg,ev_eq_den,ev_eq_den,den_eq_lin,den_eq_lin];ring
  | lt a b =>
    show Int.sub (Int.sub (ev env b) (ev env a)) 1=_
    rw [isub,isub,nfL,zki,zki,zkg,zku,ev_eq_den,ev_eq_den,den_eq_lin,
      den_eq_lin];ring
  | ge a b =>
    show Int.sub (ev env a) (ev env b)=_
    rw [isub,nfL,zki,zkg,ev_eq_den,ev_eq_den,den_eq_lin,den_eq_lin];ring
  | gt a b =>
    show Int.sub (Int.sub (ev env a) (ev env b)) 1=_
    rw [isub,isub,nfL,zki,zki,zkg,zku,ev_eq_den,ev_eq_den,den_eq_lin,
      den_eq_lin];ring
  | eq a b =>
    show Int.sub (ev env b) (ev env a)=_
    rw [isub,nfL,zki,zkg,ev_eq_den,ev_eq_den,den_eq_lin,den_eq_lin];ring
theorem zky (r:R):bnd (rn r) (nfL r):=by
  have h1:bnd 1 [-1]:=by simp [bnd]
  cases r with
  | le a b =>
    have:=zkk (bnd_lin b) (zkh (-1) (bnd_lin a))
    exact bnd_mono (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | lt a b =>
    have:=zkk (zkk (bnd_lin b) (zkh (-1) (bnd_lin a))) h1
    exact bnd_mono (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | ge a b =>
    have:=zkk (bnd_lin a) (zkh (-1) (bnd_lin b))
    exact bnd_mono (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | gt a b =>
    have:=zkk (zkk (bnd_lin a) (zkh (-1) (bnd_lin b))) h1
    exact bnd_mono (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
  | eq a b =>
    have:=zkk (bnd_lin b) (zkh (-1) (bnd_lin a))
    exact bnd_mono (by show _<=Nat.add (Nat.add (nrm a) (nrm b)) 1;(try simp) <;> omega) this
theorem val_nonneg (r:R) (h:rden env r):0<=val env r/\(zkB r=true->val env r=0):=by
  cases r with
  | le a b =>
    have h' : den env a<=den env b:=h
    refine ⟨?_,fun he => absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (ev env b) (ev env a)
    rw [isub,ev_eq_den,ev_eq_den];omega
  | lt a b =>
    have h' : den env a < den env b:=h
    refine ⟨?_,fun he => absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (Int.sub (ev env b) (ev env a)) 1
    rw [isub,isub,ev_eq_den,ev_eq_den];omega
  | ge a b =>
    have h' : den env a>=den env b:=h
    refine ⟨?_,fun he => absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (ev env a) (ev env b)
    rw [isub,ev_eq_den,ev_eq_den];omega
  | gt a b =>
    have h' : den env a > den env b:=h
    refine ⟨?_,fun he => absurd (show false=true from he) Bool.false_ne_true⟩
    show 0<=Int.sub (Int.sub (ev env a) (ev env b)) 1
    rw [isub,isub,ev_eq_den,ev_eq_den];omega
  | eq a b =>
    have h' : den env a=den env b:=h
    have hv:val env (.eq a b)=0:=by
      show Int.sub (ev env b) (ev env a)=0
      rw [isub,ev_eq_den,ev_eq_den];omega
    exact ⟨by rw [hv],fun _ => hv⟩
def zkl:List R->List Int->List Int
  | r :: rs,w :: ws => zkm (zkl rs ws) (zkj w (nfL r))
  | _,_ => []
theorem run_nil (ws:List Int):run env [] ws=(0,0,true):=rfl
theorem zkK (r:R) (rs:List R):run env (r :: rs) []=(0,0,true):=rfl
theorem zkv (r:R) (rs:List R) (w:Int) (ws:List Int) :
  run env (r :: rs) (w :: ws) =
   (Int.add (run env rs ws).1 (Int.mul w (val env r)),
    Nat.add (run env rs ws).2.1 (Nat.mul w.natAbs (rn r)),
    (zkB r || decide (0<=w)) && (run env rs ws).2.2):=rfl
theorem run_fst:∀ (rs:List R) (ws:List Int),(run env rs ws).1=dot (zkl rs ws) (1 :: env)
  | [],ws => by rw [run_nil];cases ws <;> simp [zkl,dot]
  | r :: rs,[] => by rw [zkK];simp [zkl,dot]
  | r :: rs,w :: ws => by
    rw [zkv,zkl,zki,zkg,← run_fst rs ws,← val_eq];rfl
theorem run_bnd:∀ (rs:List R) (ws:List Int),bnd (run env rs ws).2.1 (zkl rs ws)
  | [],ws => by cases ws <;> simp [zkl,bnd]
  | r :: rs,[] => by simp [zkl,bnd]
  | r :: rs,w :: ws => by
    rw [zkv,zkl]
    exact zkk (run_bnd rs ws) (zkh w (zky r))
theorem zkL (env' : List Int):∀ (rs:List R) (ws:List Int),
    (run env rs ws).2=(run env' rs ws).2
  | [],ws => rfl
  | r :: rs,[] => rfl
  | r :: rs,w :: ws => by
    rw [zkv,zkv]
    have:=zkL env' rs ws
    simp only [Prod.ext_iff] at this
    simp [this.1,this.2]
theorem zkw (r:R) (rs:List R):All env (r :: rs)=(rden env r/\All env rs):=rfl
theorem run_nonneg (envB:List Int):∀ (rs:List R) (ws:List Int),All env rs →
    (run envB rs ws).2.2=true->0<=dot (zkl rs ws) (1 :: env)
  | [],ws,_,_ => by cases ws <;> simp [zkl,dot]
  | r :: rs,[],_,_ => by simp [zkl,dot]
  | r :: rs,w :: ws,h,hok => by
    rw [zkw] at h
    rw [zkv] at hok
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hok
    have ih:=run_nonneg envB rs ws h.2 hok.2
    have hv:=val_nonneg env r h.1
    rw [zkl,zki,zkg,← val_eq]
    rcases hok.1 with he|hw
    · rw [hv.2 he];omega
    · have:=Int.mul_nonneg hw hv.1;omega
def zko (B:Int):Nat->Int->List Int
  | 0,_ => []
  | n+1,p => p :: zko B n (p*B)
theorem zkt (B p x:Int) (l:List Int) :
  zkp B p (x :: l)=(decide (x=p) && zkp B (Int.mul p B) l):=rfl
theorem zkr (B:Int):∀ (l:List Int) (p:Int),zkp B p l=true->l=zko B l.length p
  | [],p,_ => rfl
  | x :: l,p,h => by
    rw [zkt] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have ih:=zkr B l _ h.2
    rw [List.length_cons,zko,h.1]
    exact congrArg (List.cons p) ih
theorem zkC (B:Int):∀ (n:Nat) (g:List Int) (p q:Int),
    dot g (zko B n (p*q))=p*dot g (zko B n q)
  | 0,g,p,q => by cases g <;> simp [zko,dot]
  | n+1,[],p,q => by simp [zko,dot]
  | n+1,x :: g,p,q => by
    rw [zko,zko,dot,dot,mul_assoc,zkC B n g p (q*B)];ring
theorem zkE (B h a:Int) (M:Nat) (hB:2*(M:Int) < B) (ha:a.natAbs<=M)
  (hs:(a+B*h).natAbs<=M):h=0:=by
 rcases lt_trichotomy h 0 with hl|he|hg
 ·have:B*h<= -B:=by nlinarith
  omega
 ·exact he
 ·have:B<=B*h:=by nlinarith
  omega
theorem zkF (B:Int) (M:Nat) (hB:2*(M:Int) < B) :
    ∀ (n:Nat) (g:List Int),bnd M g->dot g (zko B n 1)=0 →
      ∀ e:List Int,e.length=n->dot g e=0
  | 0,g,_,_,e,he => by
    rw [List.length_eq_zero_iff] at he;subst he;cases g <;> rfl
  | n+1,[],_,_,e,_ => by cases e <;> rfl
  | n+1,a :: g,hb,h0,e,he => by
    rw [bnd_cons] at hb
    rw [zko,dot,mul_one,show (1:Int)*B=B*1 by ring,zkC] at h0
    have hz:=zkE B (dot g (zko B n 1)) a M hB hb.1 (by rw [h0];simp)
    rw [hz] at h0
    have ha:a=0:=by simpa using h0
    cases e with
    | nil => simp at he
    | cons x e =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at he
      rw [dot,ha,zkF B M hB n g hb.2 hz e he];simp
theorem fin_eq (B V:Int) (m:Nat) (ok:Bool) :
  fin B (V,m,ok)=(ok && decide (V < 0) && decide (Int.neg V<=(m:Int)) && decide (2*(m:Int) < B)):=
 rfl
theorem YKF (envB:List Int) (B:Int) (rs:List R) (ws:List Int) :
  YKH envB B rs ws=(zkp B B envB && fin B (run envB rs ws)):=rfl
end Sound
theorem zkz (env envB:List Int) (B:Int) (rs:List R) (ws:List Int) (h:All env rs)
    (ai:env.length=envB.length) (hc:YKH envB B rs ws=true):False:=by
  rw [YKF] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨a8,a7⟩:=hc
  have hV:=run_fst envB rs ws
  have hM:=run_bnd envB rs ws
  have a9:=run_nonneg env envB rs ws h
  generalize hr:run envB rs ws=t at a7 hV hM a9
  obtain ⟨V,m,ok⟩:=t
  rw [fin_eq] at a7
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a7
  obtain ⟨⟨⟨a9',hneg⟩,hVm⟩,hB⟩:=a7
  have h0:=a9 a9'
  simp only at hV hM
  have hVm' : -V<=(m:Int):=hVm
  have a8':=zkr B envB B a8
  generalize hf:zkl rs ws=f at hV hM h0
  cases f with
  | nil => simp only [dot] at hV;omega
  | cons c g =>
    rw [bnd_cons] at hM
    have hV' : V=c+dot g envB:=by rw [hV,dot,mul_one]
    have hmul:=zkC B envB.length g B 1
    rw [mul_one] at hmul
    have aj:dot g envB=B*dot g (zko B envB.length 1):=by
      rw [← hmul];exact congrArg (dot g) a8'
    rw [aj] at hV'
    have hz:=zkE B (dot g (zko B envB.length 1)) c m hB hM.1 (by rw [← hV'];omega)
    have ab:=zkF B m hB envB.length g hM.2 hz env ai
    rw [dot,mul_one,ab,add_zero] at h0
    rw [hz,mul_zero,add_zero] at hV'
    omega
theorem zkM (env envB:List Int) (B:Int) (rs:List R) (ws:List Int) (h:All env rs)
  (a7:env.length=envB.length) (hc:YKH envB B rs ws=true):False:=
 zkz env envB B rs ws h a7 hc
noncomputable def YKE (B:Int) (n:Nat) (p:Int):List Int:=
 @Nat.rec (fun _ => Int->List Int) (fun _ => []) (fun _ ih p => p :: ih (Int.mul p B)) n p
theorem zkG (B:Int):∀ (n:Nat) (p:Int),(YKE B n p).length=n
  | 0,_ => rfl
  | n+1,p => by
    show (p :: YKE B n (Int.mul p B)).length=n+1
    rw [List.length_cons,zkG B n]
theorem YKK (env:List Int) (N:Nat) (B:Int) (rs:List R) (ws:List Int)
  (h:All env rs) (a7:env.length=N)
  (hc:YKH (YKE B N B) B rs ws=true):False:=
 zkM env (YKE B N B) B rs ws h (by rw [zkG];exact a7) hc
structure C where
  rs:List R
  ws:List Int
def bb (n:Nat):Int:=
 if n<=10 then 2147483648 else if 22<=n then 33554432 else 72057594037927936
noncomputable def okC (n:Nat) (c:C):Bool:=
 @C.casesOn (fun _ => Bool) c (fun rs ws =>
  fin (bb n) (run (YKE (bb n) n (bb n)) rs ws))
noncomputable def YKv (n:Nat) (cs:List C):Bool:=
 @List.rec C (fun _ => Bool) true (fun c _ ih => okC n c && ih) cs
def dflt:C:=⟨[.le (.k 1) (.k 0)],[1]⟩
@[reducible] noncomputable def getC (cs:List C) (i:Nat):C:=
 @List.rec C (fun _ => Nat->C) (fun _ => dflt)
  (fun c _ ih i => @Nat.casesOn (fun _ => C) i c (fun j => ih j)) cs i
theorem YKL (B:Int) (m:Nat):∀ p:Int,zkp B p (YKE B m p)=true:=by
  induction m with
  | zero => intro p;rfl
  | succ m ih =>
    intro p
    show (decide (p=p) && zkp B (Int.mul p B) (YKE B m (Int.mul p B)))=true
    rw [ih];simp
theorem zkx (n:Nat):okC n dflt=true:=by
 show fin (bb n) (run (YKE (bb n) n (bb n)) [.le (.k 1) (.k 0)] [1])=true
 generalize YKE (bb n) n (bb n)=l
 unfold bb
 split_ifs <;> rfl
theorem zks (n:Nat):∀ (cs:List C) (i:Nat),YKv n cs=true->okC n (getC cs i)=true
  | [],_,_ => zkx n
  | c :: cs,i,h => by
    have h' : (okC n c && YKv n cs)=true:=h
    rw [Bool.and_eq_true] at h'
    cases i with
    | zero => exact h'.1
    | succ j => exact zks n cs j h'.2
theorem YKB (env:List Int) (n:Nat) (cs:List C) (h:YKv n cs=true) (i:Nat)
    (hs:All env (getC cs i).rs) (a7:env.length=n):False:=by
  have hc:=zks n cs i h
  revert hs hc
  cases getC cs i with
  | mk rs ws =>
    intro hs hc
    apply YKK env n (bb n) rs ws hs a7
    rw [YKF,YKL]
    exact hc
@[reducible] noncomputable def ApplyRows (env:List Int) (rs:List R):Prop:=
 @List.rec R (fun _ => Prop) False (fun r _ ih => rden env r->ih) rs
theorem YKI (env:List Int) (rs:List R) (notAll:All env rs->False) :
    ApplyRows env rs:=by
  induction rs with
  | nil => exact notAll True.intro
  | cons r rs ih =>
    change rden env r->ApplyRows env rs
    exact fun h => ih (fun rest => notAll ⟨h,rest⟩)
theorem YKD (env:List Int) (n:Nat) (cs:List C) (h:YKv n cs=true) (i:Nat)
  (a7:env.length=n):ApplyRows env (getC cs i).rs:=
 YKI env _ (fun hs => YKB env n cs h i hs a7)
theorem f1 {x0:Int} {cs:List C} (h:YKv 1 cs=true) (i:Nat) :
  ApplyRows [x0] (getC cs i).rs:=
 YKD [x0] 1 cs h i rfl
theorem f2 {x0 x1:Int} {cs:List C} (h:YKv 2 cs=true) (i:Nat) :
  ApplyRows [x0,x1] (getC cs i).rs:=
 YKD [x0,x1] 2 cs h i rfl
theorem f3 {x0 x1 x2:Int} {cs:List C} (h:YKv 3 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2] (getC cs i).rs:=
 YKD [x0,x1,x2] 3 cs h i rfl
theorem f4 {x0 x1 x2 x3:Int} {cs:List C} (h:YKv 4 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3] (getC cs i).rs:=
 YKD [x0,x1,x2,x3] 4 cs h i rfl
theorem f5 {x0 x1 x2 x3 x4:Int} {cs:List C} (h:YKv 5 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4] 5 cs h i rfl
theorem f6 {x0 x1 x2 x3 x4 x5:Int} {cs:List C} (h:YKv 6 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5] 6 cs h i rfl
theorem f7 {x0 x1 x2 x3 x4 x5 x6:Int} {cs:List C} (h:YKv 7 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6] 7 cs h i rfl
theorem f8 {x0 x1 x2 x3 x4 x5 x6 x7:Int} {cs:List C} (h:YKv 8 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7] 8 cs h i rfl
theorem f9 {x0 x1 x2 x3 x4 x5 x6 x7 x8:Int} {cs:List C} (h:YKv 9 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8] 9 cs h i rfl
theorem f10 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9:Int} {cs:List C} (h:YKv 10 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9] 10 cs h i rfl
theorem f11 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10:Int} {cs:List C} (h:YKv 11 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10] 11 cs h i rfl
theorem f12 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11:Int} {cs:List C} (h:YKv 12 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11] 12 cs h i rfl
theorem f13 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12:Int} {cs:List C} (h:YKv 13 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12] 13 cs h i rfl
theorem f14 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13:Int} {cs:List C} (h:YKv 14 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13] 14 cs h i rfl
theorem f15 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14:Int} {cs:List C} (h:YKv 15 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14] 15 cs h i rfl
theorem f16 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15:Int} {cs:List C} (h:YKv 16 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] 16 cs h i rfl
theorem f17 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16:Int} {cs:List C} (h:YKv 17 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16] 17 cs h i rfl
theorem f18 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17:Int} {cs:List C} (h:YKv 18 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17] 18 cs h i rfl
theorem f19 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18:Int} {cs:List C} (h:YKv 19 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18] 19 cs h i rfl
theorem f20 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19:Int} {cs:List C} (h:YKv 20 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19] 20 cs h i rfl
theorem f21 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20:Int} {cs:List C} (h:YKv 21 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20] 21 cs h i rfl
theorem f22 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21:Int} {cs:List C} (h:YKv 22 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21] 22 cs h i rfl
theorem f23 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22:Int} {cs:List C} (h:YKv 23 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22] 23 cs h i rfl
theorem f24 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23:Int} {cs:List C} (h:YKv 24 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23] 24 cs h i rfl
theorem f25 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24:Int} {cs:List C} (h:YKv 25 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24] 25 cs h i rfl
theorem f26 {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25:Int} {cs:List C} (h:YKv 26 cs=true) (i:Nat) :
  ApplyRows [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25] (getC cs i).rs:=
 YKD [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15,x16,x17,x18,x19,x20,x21,x22,x23,x24,x25] 26 cs h i rfl
end ProximityPrize.SubmissionBinaryLower.FQ
