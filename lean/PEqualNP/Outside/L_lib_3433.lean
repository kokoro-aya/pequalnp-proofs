import PEqualNP.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Perm

namespace PEqualNP.Outside.L_lib_3433_aux

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Sig (X : Type*) := X → Bool
def combine {X : Type*} (op : Bool) (a b : Sig X) : Sig X :=
  fun x=>if op then a x && b x else a x || b x

inductive Steps {X : Type*} (start : List (Sig X)) : ℕ → List (Sig X) → Prop where
  | nil : Steps start 0 start
  | snoc {k bank a b} (prior : Steps start k bank) (op : Bool) (ha : a∈bank) (hb : b∈bank) :
      Steps start (k+1) (combine op a b :: bank)

def Built {X : Type*} (start : List (Sig X)) (cap : ℕ) (outputs : List (Sig X)) : Prop :=
  ∃ k≤cap,∃ bank,Steps start k bank ∧ outputs⊆bank

variable {X : Type*} {A B D H : List (Sig X)} {i j k : ℕ}
theorem Steps.keep (s : Steps A k B) : A⊆B := by
  induction s with
  | nil => exact List.Subset.refl _
  | snoc _ _ _ _ ih => exact List.subset_cons_of_subset _ ih

theorem Steps.replay (s : Steps A k B) {A' : List (Sig X)} (sub : A⊆A') :
    ∃ B',Steps A' k B' ∧ B⊆B' := by
  induction s with
  | nil => exact ⟨A',.nil,sub⟩
  | snoc _ op ha hb ih =>
    obtain ⟨tail,p,h⟩:=ih
    exact ⟨_,p.snoc op (h ha) (h hb),List.cons_subset_cons _ h⟩

theorem Steps.append (p : Steps A i B) (s : Steps B j D) : Steps A (i+j) D := by
  induction s with
  | nil => simpa using p
  | snoc _ op ha hb ih => exact ih.snoc op ha hb

theorem Built.free (sub : B⊆A) : Built A 0 B := ⟨0,le_rfl,A,.nil,sub⟩
theorem Built.cost (h : Built A i B) (le : i≤j) : Built A j B := by
  obtain ⟨k,lk,a,s,inc⟩:=h;exact ⟨k,lk.trans le,a,s,inc⟩
theorem Built.select (h : Built A i B) (sub : D⊆B) : Built A i D := by
  obtain ⟨k,lk,a,s,inc⟩:=h;exact ⟨k,lk,a,s,List.Subset.trans sub inc⟩
theorem Built.widen (h : Built A i B) (sub : A⊆D) : Built D i B := by
  obtain ⟨k,lk,a,s,inc⟩:=h
  obtain ⟨a',p,incl⟩:=s.replay sub
  exact ⟨k,lk,a',p,List.Subset.trans inc incl⟩

theorem Built.seq (h : Built A i B) (g : Built (B++A) j D) : Built A (i+j) D := by
  obtain ⟨r,lr,old,p,x⟩:=h;obtain ⟨s,ls,new,q,y⟩:=g
  obtain ⟨new',q',z⟩:=q.replay (List.append_subset.mpr ⟨x,p.keep⟩)
  exact ⟨r+s,Nat.add_le_add lr ls,_,p.append q',List.Subset.trans y z⟩

theorem Built.combine (h : Built A i B) (g : Built A j D) : Built A (i+j) (B++D) := by
  obtain ⟨r,lr,old,p,x⟩:=h;obtain ⟨s,ls,new,q,y⟩:=g
  obtain ⟨new',q',z⟩:=q.replay p.keep
  exact ⟨r+s,Nat.add_le_add lr ls,_,p.append q',List.append_subset.mpr ⟨List.Subset.trans x q'.keep,List.Subset.trans y z⟩⟩

theorem Built.gate {a b : Sig X} (op : Bool) (ha : a∈A) (hb : b∈A) : Built A 1 [BandTransfer.combine op a b] :=
  ⟨1,le_rfl,_,Steps.nil.snoc op ha hb,by simp⟩

theorem Built.collect {ι : Type*} (indices : List ι) (F : ι→List (Sig X))
    (build : ∀ t∈indices,Built A k (F t)) : Built A (indices.length*k) (indices.flatMap F) := by
  induction indices with
  | nil => simpa using (Built.free (A:=A) (List.nil_subset A))
  | cons a as ih =>
    have head:=build a (List.mem_cons_self ..)
    have tail:=ih (fun t ht=>build t (List.mem_cons_of_mem a ht))
    simpa [Nat.succ_mul,Nat.add_comm] using head.combine tail

theorem Built.withStart {A D : List (Sig X)} {k} (p : Built A k D) : Built A k (D++A) := by
  obtain ⟨r,le,B,s,sub⟩:=p;exact ⟨r,le,B,s,List.append_subset.mpr ⟨sub,s.keep⟩⟩
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Input (n : ℕ) := Fin n → Bool
def zero {X : Type*} : Sig X := fun _=>false
def one {X : Type*} : Sig X := fun _=>true
def input {n} (i : Fin n) : Sig (Input n) := fun x=>x i
def basis (n : ℕ) : List (Sig (Input n)) := zero :: one :: (List.finRange n).map input
theorem zeroMem (n) : zero∈basis n := by simp [basis]
theorem oneMem (n) : one∈basis n := by simp [basis]
theorem inputMem {n} (i : Fin n) : input i∈basis n := by simp [basis]

def wires {n} (gs : List Gate) (x : Input n) := (Circuit.mk gs 0).wires (List.ofFn x)
theorem wiresSnoc {n} (gs : List Gate) (g : Gate) (x : Input n) :
    wires (gs++[g]) x=wires gs x++[g.op.eval (g.inputs.map (fun i=>(wires gs x).getD i false))] := by
  simp [wires,Circuit.wires]
theorem wiresLength {n} (gs : List Gate) (x : Input n) : (wires gs x).length=n+gs.length := by
  induction gs using List.reverseRecOn with
  | nil => simp [wires,Circuit.wires]
  | append_singleton _ _ ih => simp [wiresSnoc,ih,Nat.add_assoc]
def realizes {n} (gs : List Gate) (f : Sig (Input n)) :=
  ∃ w<n+gs.length,∀ x,(wires gs x).getD w false=f x
theorem oldWire {n} {gs : List Gate} {f : Sig (Input n)} (h : realizes gs f) (g : Gate) :
    realizes (gs++[g]) f := by
  obtain ⟨w,lt,correct⟩:=h
  refine ⟨w,by simp;omega, fun x=>?_⟩
  rw [wiresSnoc,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rwa [wiresLength]),←List.getD_eq_getElem?_getD]
  exact correct x
theorem lastWire {n} (gs : List Gate) (g : Gate) :
    realizes (gs++[g]) (fun x : Input n=>g.op.eval (g.inputs.map (fun i=>(wires gs x).getD i false))) := by
  refine ⟨n+gs.length,by simp,fun x=>?_⟩
  rw [wiresSnoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (le_of_eq (wiresLength gs x)),wiresLength]
  simp
def legal (gs : List Gate) := Monotone2 (Circuit.mk gs 0)
theorem legalSnoc {gs} (h : legal gs) {g} (hg : g.op∈({GateOp.and,GateOp.or} : Set GateOp) ∧ g.inputs.length≤2) :
    legal (gs++[g]) := by
  intro v hv
  rcases List.mem_append.mp hv with old|new
  · exact h v old
  · simpa only [List.mem_singleton.mp new] using hg

theorem physicalSteps {n k} {B : List (Sig (Input n))} (s : Steps (basis n) k B) :
    ∃ gs : List Gate,legal gs ∧ gs.length=2+k ∧ ∀ f∈B,realizes gs f := by
  induction s with
  | nil =>
    let low : Gate := ⟨.or,[]⟩
    let high : Gate := ⟨.and,[]⟩
    refine ⟨[low,high],?_,rfl,?_⟩
    · intro g hg
      change g∈[low,high] at hg
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
      rcases hg with rfl|rfl <;> simp [low,high]
    · intro f hf
      simp only [basis,List.mem_cons,List.mem_map] at hf
      rcases hf with rfl|rfl|⟨i,_,rfl⟩
      · exact oldWire (lastWire [] low (n:=n)) high
      · exact lastWire [low] high
      · apply oldWire (gs:=[low]) _ high
        apply oldWire (gs:=[]) _ low
        exact ⟨i.val,by simpa using i.isLt,fun x=>by simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,input]⟩
  | @snoc k bank a b earlier op ha hb ih =>
    obtain ⟨gs,law,nG,holds⟩:=ih
    obtain ⟨u,hu,au⟩:=holds a ha
    obtain ⟨v,hv,bv⟩:=holds b hb
    let g : Gate := ⟨if op then .and else .or,[u,v]⟩
    refine ⟨gs++[g],legalSnoc law (by cases op <;> simp [g]),by simp [nG,Nat.add_assoc],?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|old
    · have h:=lastWire (n:=n) gs g
      convert h using 1
      funext x
      have ueq:=au x; have veq:=bv x
      simp only [List.getD_eq_getElem?_getD] at ueq veq
      cases op <;> simp [g,combine,GateOp.eval,ueq,veq]
    · exact oldWire (holds _ old) g

theorem toCircuit {n cap} {f : Sig (Input n)} (b : Built (basis n) cap [f]) :
    ∃ C : Circuit,Monotone2 C ∧ C.size≤cap+2 ∧ ∀ x,C.eval (List.ofFn x)=f x := by
  obtain ⟨k,lk,bank,steps,sub⟩:=b
  obtain ⟨gs,leg,len,all⟩:=physicalSteps steps
  obtain ⟨w,_,works⟩:=all f (sub (List.mem_singleton_self _))
  exact ⟨⟨gs,w⟩,leg,by change gs.length≤cap+2;omega,works⟩
end BandTransfer

namespace BandTransfer
variable {X : Type*}
def count (L : List (Sig X)) (x : X) := (L.filter (fun f=>f x)).length
def threshold (L : List (Sig X)) (k : ℕ) : Sig X := fun x=>decide (k≤count L x)
def table (L : List (Sig X)) := (List.range (L.length+1)).map (threshold L)
theorem countLe (L : List (Sig X)) (x) : count L x≤L.length := List.length_filter_le ..
theorem thresholdZero (L : List (Sig X)) : threshold L 0=one := by funext x;simp [threshold,one]
theorem thresholdLarge {L : List (Sig X)} {k} (h : L.length<k) : threshold L k=zero := by
  funext x;simp [threshold,zero,show ¬k≤count L x from by have:=countLe L x;omega]
theorem thresholdStep (a : Sig X) (L : List (Sig X)) (j : ℕ) :
    threshold (a::L) (j+1)=combine false (threshold L (j+1)) (combine true a (threshold L j)) := by
  funext x
  change decide (j+1≤count (a::L) x)=(decide (j+1≤count L x) || (a x && decide (j≤count L x)))
  cases hx : a x with
  | false =>
    have eq : count (a::L) x=count L x := by simp [count,hx]
    simp [eq]
  | true =>
    have eq : count (a::L) x=count L x+1 := by simp [count,hx]
    by_cases yes : j≤count L x
    · simp [eq,yes]
    · have too : ¬j+1≤count L x := by omega
      simp [eq,yes,too]

theorem thresholdIn {L A : List (Sig X)} (t : table L⊆A) (z : zero∈A) (j : ℕ) : threshold L j∈A := by
  by_cases h : j≤L.length
  · exact t (List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩)
  · rwa [thresholdLarge (Nat.lt_of_not_ge h)]
theorem Built.andOr {A : List (Sig X)} {a b c : Sig X} (ha : a∈A) (hb : b∈A) (hc : c∈A) :
    Built A 2 [BandTransfer.combine false a (BandTransfer.combine true b c)] := by
  exact (Built.gate true hb hc).seq (Built.gate false (List.mem_append_right _ ha) (by simp))

theorem thresholdBank {A : List (Sig X)} (z : zero∈A) (o : one∈A) (L : List (Sig X)) (raw : L⊆A) :
    Built A (L.length*(L.length+1)) (table L) := by
  induction L with
  | nil =>
    have e : table ([] : List (Sig X))=[one] := by simp [table,List.range_succ,thresholdZero]
    rw [e];exact Built.free (by simpa using o)
  | cons a L ih =>
    have first:=ih (List.cons_subset.mp raw).2
    let B:=table L++A
    have tab : table L⊆B := List.subset_append_left .. 
    have old : A⊆B := List.subset_append_right ..
    have oneStep (j : ℕ) : Built B 2 [threshold (a::L) (j+1)] := by
      rw [thresholdStep]
      exact Built.andOr (thresholdIn tab (old z) _) (old ((List.cons_subset.mp raw).1)) (thresholdIn tab (old z) _)
    let I:=List.range (L.length+1)
    let F (j : ℕ):=[threshold (a::L) (j+1)]
    have new:=Built.collect I F (fun j _=>oneStep j)
    have incl : table (a::L)⊆I.flatMap F++B := by
      intro v mem;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp mem
      cases j with
      | zero => rw [thresholdZero];exact List.mem_append_right _ (old o)
      | succ j =>
        apply List.mem_append_left
        apply List.mem_flatMap.mpr
        exact ⟨j,List.mem_range.mpr (by have:=List.mem_range.mp hj;simp only [List.length_cons] at this;omega),List.mem_singleton_self _⟩
    have priced:=first.seq (new.withStart.select incl)
    apply priced.cost
    simp only [I,List.length_range,List.length_cons]
    nlinarith

theorem buildThreshold {A : List (Sig X)} (z : zero∈A) (o : one∈A) (L : List (Sig X)) (raw : L⊆A) (j) :
    Built A (L.length*(L.length+1)) [threshold L j] := by
  apply (thresholdBank z o L raw).withStart.select
  intro b hb; obtain rfl:=List.mem_singleton.mp hb
  exact thresholdIn (List.subset_append_left ..) (List.mem_append_right _ z) j
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {X : Type*}
abbrev Rail (X : Type*) := Sig X × Sig X
def lowRail : Rail X := (zero,one)
def highRail : Rail X := (one,zero)
def binRail (op : Bool) (a b : Rail X) : Rail X :=
  (combine op a.1 b.1,combine (!op) a.2 b.2)
def railOp (op : GateOp) (v : List (Rail X)) : Rail X :=
  match op,v with
  | .not, [] => highRail
  | .not, a::_ => a.swap
  | .and, [] => highRail
  | .and, [a] => a
  | .and, a::b::_ => binRail true a b
  | _, [] => lowRail
  | _, [a] => a
  | _, a::b::_ => binRail false a b

def emit (rs : List (Rail X)) (g : Gate) :=
  railOp g.op (g.inputs.map fun i=>rs.getD i lowRail)
def railRun (gs : List Gate) (rs : List (Rail X)) := gs.foldl (fun old g=>old++[emit old g]) rs
def boolRun (gs : List Gate) (vs : List Bool) := gs.foldl
  (fun old (g : Gate)=>old++[g.op.eval (g.inputs.map fun i=>old.getD i false)]) vs

def cmp (up sim ref : Bool) : Prop := if up then ref=true → sim=true else ref=false → sim=false
def good (up : Bool) (x : X) (a : Rail X) (v : Bool) :=
  cmp up (a.1 x) v ∧ cmp up (a.2 x) (!v)
theorem goodLow (up : Bool) (x : X) : good up x lowRail false := by cases up <;> simp [good,cmp,lowRail,highRail,one,zero]
theorem goodHigh (up : Bool) (x : X) : good up x highRail true := by cases up <;> simp [good,cmp,lowRail,highRail,one,zero]
theorem goodSwap {up x v} {a : Rail X} (h : good up x a v) : good up x a.swap (!v) := by
  simpa [good,Bool.not_not] using And.intro h.2 h.1
theorem scalarBin : ∀ (up op p q r s a b : Bool),cmp up p a ∧ cmp up q (!a) →
    cmp up r b ∧ cmp up s (!b) →
    cmp up (if op then p && r else p || r) (if op then a && b else a || b) ∧
    cmp up (if !op then q && s else q || s) (!(if op then a && b else a || b)) := by
  intro up op p q r s a b;cases up <;> cases op <;> cases a <;> cases b <;> simp [cmp] <;> (first | tauto | intro h1 h2 h3; simp_all)
theorem goodBin {up x v w} {a b : Rail X} (op : Bool) (ha : good up x a v) (hb : good up x b w) :
    good up x (binRail op a b) (if op then v && w else v || w) :=
  scalarBin up op _ _ _ _ v w ha hb

def Agree (up : Bool) (x : X) (rs : List (Rail X)) (vs : List Bool) :=
  rs.length=vs.length ∧ ∀ i,good up x (rs.getD i lowRail) (vs.getD i false)
theorem agreeAppend {up x} {rs : List (Rail X)} {vs a v} (h : Agree up x rs vs) (u : good up x a v) :
    Agree up x (rs++[a]) (vs++[v]) := by
  refine ⟨by simp [h.1],?_⟩
  intro i
  simp only [List.getD_eq_getElem?_getD]
  by_cases lo : i<rs.length
  · have lo' : i<vs.length:=h.1 ▸ lo
    rw [List.getElem?_append_left lo,List.getElem?_append_left lo']
    exact h.2 i
  · have le : rs.length ≤ i :=by omega
    rw [List.getElem?_append_right le,List.getElem?_append_right (h.1 ▸ le),←h.1]
    cases j : i-rs.length with
    | zero => exact u
    | succ j => simp; exact goodLow up x

def lawful (g : Gate) := g.op∈({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length≤2
theorem agreeGate {up x} {rs : List (Rail X)} {vs} (h : Agree up x rs vs) {g : Gate} (law : lawful g) :
    good up x (emit rs g) (g.op.eval (g.inputs.map fun i=>vs.getD i false)) := by
  obtain ⟨op,ins⟩:=g
  obtain ⟨ops,len⟩:=law
  change op=.and ∨ op=.or ∨ op=.not at ops
  change ins.length≤2 at len
  cases ins with
  | nil => rcases ops with rfl|rfl|rfl <;> first | exact goodHigh up x | exact goodLow up x
  | cons i tail =>
    cases tail with
    | nil => rcases ops with rfl|rfl|rfl <;>
        first | simpa [emit,railOp,GateOp.eval] using h.2 i | exact goodSwap (h.2 i)
    | cons j rest =>
      have emp : rest=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len;omega)
      subst rest
      rcases ops with rfl|rfl|rfl
      · simpa [emit,railOp,GateOp.eval] using goodBin true (h.2 i) (h.2 j)
      · simpa [emit,railOp,GateOp.eval] using goodBin false (h.2 i) (h.2 j)
      · exact goodSwap (h.2 i)

theorem agreeRun {up x} (gs : List Gate) (law : ∀ g∈gs,lawful g) {rs : List (Rail X)} {vs} (h : Agree up x rs vs) :
    Agree up x (railRun gs rs) (boolRun gs vs) := by
  induction gs generalizing rs vs with
  | nil => exact h
  | cons g gs ih =>
    exact ih (fun j jm=>law j (List.mem_cons_of_mem _ jm)) (agreeAppend h (agreeGate h (law g (List.mem_cons_self ..))))

def signals (rs : List (Rail X)) := rs.flatMap (fun p=>[p.1,p.2])
theorem inSignals {p : Rail X} {rs} (m : p∈rs) : p.1∈signals rs ∧ p.2∈signals rs :=
  ⟨List.mem_flatMap.mpr ⟨p,m,by simp⟩,List.mem_flatMap.mpr ⟨p,m,by simp⟩⟩
theorem pinIn {rs : List (Rail X)} {A} (z : zero∈A) (o : one∈A) (all : signals rs⊆A) (i : ℕ) :
    (rs.getD i lowRail).1∈A ∧ (rs.getD i lowRail).2∈A := by
  by_cases h : i<rs.length
  · have m : rs.getD i lowRail∈rs := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
    exact (inSignals m).imp (fun p=>all p) (fun p=>all p)
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : rs.length ≤ i),lowRail] using And.intro z o

theorem emitBuilt {rs : List (Rail X)} {A} (z : zero∈A) (o : one∈A) (all : signals rs⊆A)
    (g : Gate) (law : lawful g) : Built A 2 [(emit rs g).1,(emit rs g).2] := by
  obtain ⟨op,ins⟩:=g;obtain ⟨ops,len⟩:=law
  change op=.and ∨ op=.or ∨ op=.not at ops
  have free (a b : Sig X) (am : a∈A) (bm : b∈A) : Built A 2 [a,b] :=
    (Built.free (by simp [am,bm])).cost (by decide : 0≤2)
  cases ins with
  | nil => rcases ops with rfl|rfl|rfl <;> first | exact free _ _ z o | exact free _ _ o z
  | cons i tail =>
    obtain ⟨p,q⟩:=pinIn z o all i
    cases tail with
    | nil => rcases ops with rfl|rfl|rfl <;> first | exact free _ _ p q | exact free _ _ q p
    | cons j rest =>
      obtain ⟨a,b⟩:=pinIn z o all j
      rcases ops with rfl|rfl|rfl
      · exact (Built.gate true p a).combine (Built.gate false q b)
      · exact (Built.gate false p a).combine (Built.gate true q b)
      · exact free _ _ q p

theorem buildRun {A : List (Sig X)} (z : zero∈A) (o : one∈A) (rs : List (Rail X)) (raw : signals rs⊆A)
    (gs : List Gate) (law : ∀ g∈gs,lawful g) : Built A (2*gs.length) (signals (railRun gs rs)) := by
  induction gs using List.reverseRecOn with
  | nil => exact Built.free raw
  | append_singleton gs g ih =>
    have old:=ih (fun j m=>law j (List.mem_append_left _ m))
    let r:=railRun gs rs
    let bank:=signals r++A
    have next:=emitBuilt (rs:=r) (A:=bank) (List.mem_append_right _ z) (List.mem_append_right _ o)
      (List.subset_append_left ..) g (law g (by simp))
    have sub : signals (r++[emit r g])⊆[(emit r g).1,(emit r g).2]++bank := by
      intro a m
      simp only [signals,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append] at m
      exact m.elim (fun p=>List.mem_append_right _ (List.mem_append_left _ p)) (fun p=>List.mem_append_left _ p)
    have combined:=old.seq (next.withStart.select sub)
    simpa [r,railRun,List.foldl_append,Nat.mul_add] using combined
end BandTransfer

namespace BandTransfer
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {X : Type*} {n : ℕ}
def shadow (C : Circuit) (v : Fin n→Rail X) : Sig X :=
  ((railRun C.gates (List.ofFn v)).getD C.output lowRail).1

theorem inputsAgree (up : Bool) (x : X) (v : Fin n→Rail X) (a : Input n)
    (h : ∀ i,good up x (v i) (a i)) : Agree up x (List.ofFn v) (List.ofFn a) := by
  refine ⟨by simp,?_⟩
  intro i;by_cases lo : i<n
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,lo] using h ⟨i,lo⟩
  · simpa [List.getD_eq_getElem?_getD,List.getElem?_ofFn,lo] using goodLow up x

theorem shadowCompare (up : Bool) (x : X) (C : Circuit) (legal : FanInTwo C) (v : Fin n→Rail X)
    (a : Input n) (h : ∀ i,good up x (v i) (a i)) : cmp up (shadow C v x) (C.eval (List.ofFn a)) :=
  ((agreeRun C.gates legal (inputsAgree up x v a h)).2 C.output).1

theorem shadowBuilt {A : List (Sig X)} (z : zero∈A) (o : one∈A) (C : Circuit) (law : FanInTwo C)
    (v : Fin n→Rail X) (ready : ∀ i,(v i).1∈A ∧ (v i).2∈A) : Built A (2*C.size) [shadow C v] := by
  have start : signals (List.ofFn v)⊆A := by
    intro t m;obtain ⟨p,pm,tp⟩:=List.mem_flatMap.mp m
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp pm
    rcases List.mem_cons.mp tp with eq|eq
    · exact eq ▸ (ready i).1
    · exact (List.mem_singleton.mp eq) ▸ (ready i).2
  apply (buildRun z o _ start C.gates law).withStart.select
  intro f fm; obtain rfl:=List.mem_singleton.mp fm
  exact (pinIn (List.mem_append_right _ z) (List.mem_append_right _ o) (List.subset_append_left ..) C.output).1
end BandTransfer

namespace BandTransfer
variable {n : ℕ}
def ones (x : Input n) := Finset.univ.filter (fun i=>x i=true)
def raised (S : Finset (Fin n)) (x : Input n) (i : Fin n) : Bool := decide (i∈S) || x i
def outside (S : Finset (Fin n)) := (List.finRange n).map (fun i=>if i∈S then zero else input i)
theorem memOnes {x : Input n} {i} : i∈ones x ↔ x i=true := by simp [ones]
theorem raisedOnes (S : Finset (Fin n)) (x : Input n) : ones (raised S x)=ones x∪S := by
  ext i;simp [memOnes,raised,or_comm]
theorem countOutside (S : Finset (Fin n)) (x : Input n) : count (outside S) x=(ones x\S).card := by
  let p (i : Fin n) := x i=true ∧ i∉S
  have eq : ones x\S=(List.finRange n).toFinset.filter p := by ext i;simp [ones,p]
  rw [eq,List.Nodup.card_eq_countP (List.nodup_finRange n)]
  unfold count outside
  rw [←List.countP_eq_length_filter,List.countP_map]
  congr 1;funext i
  by_cases h : i∈S <;> simp [p,h,input,zero]
theorem outsideRaw (S : Finset (Fin n)) : outside S⊆basis n := by
  intro v mem;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
  split_ifs <;> first | apply zeroMem | apply inputMem
def cutoff (S : Finset (Fin n)) (j : ℕ) : Sig (Input n) := fun x=>decide (j≤(ones x\S).card)
theorem cutoffBuilt (S : Finset (Fin n)) (j : ℕ) : Built (basis n) (n*(n+1)) [cutoff S j] := by
  have eq : threshold (outside S) j=cutoff S j := by funext x;simp only [threshold,cutoff,countOutside]
  have used:=buildThreshold (zeroMem n) (oneMem n) _ (outsideRaw S) j
  rw [eq] at used
  simpa only [outside,List.length_map,List.length_finRange] using used
end BandTransfer

namespace SparseColor
theorem factorialShare (d : ℕ) : d^d≤3^d*d.factorial := by
  have t:=Real.pow_div_factorial_le_exp (x:=(d:ℝ)) (by positivity) d
  have fac : (0:ℝ)<d.factorial := by exact_mod_cast Nat.factorial_pos d
  have lhs:=(div_le_iff₀ fac).mp t
  have e : Real.exp (d:ℝ)≤(3:ℝ)^d := by
    have h:=pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le d
    simpa only [←Real.exp_nat_mul,mul_one] using h
  exact_mod_cast (lhs.trans (mul_le_mul_of_nonneg_right e fac.le))

theorem binomialTwo (a b : ℕ) (r : ℕ) :
    b^(r+1)+(r+1)*a*b^r≤(b+a)^(r+1) := by
  induction r with
  | zero => simp [Nat.add_comm]
  | succ r ih =>
    calc
      b^(r+1+1)+(r+1+1)*a*b^(r+1) ≤
          (b^(r+1)+(r+1)*a*b^r)*(b+a) := by
            rw [show (b^(r+1)+(r+1)*a*b^r)*(b+a)=
              b^(r+1+1)+(r+1+1)*a*b^(r+1)+(r+1)*a^2*b^r by ring]
            omega
      _ ≤ _ := by rw [pow_succ (b+a) (r+1)];exact Nat.mul_le_mul_right _ ih

theorem halfBlock {H B L : ℕ} (b : B≤H) (len : 0<L) (fraction : H≤L*(H-B)) :
    2*B^L≤H^L := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero len.ne'
  have h:=binomialTwo (H-B) B r
  rw [Nat.add_sub_of_le b] at h
  have add:=Nat.mul_le_mul_right (B^r) (b.trans fraction)
  rw [show B*B^r=B^(r+1) by ring] at add
  change 2*B^(r+1)≤H^(r+1)
  change B^(r+1)≤(r+1)*(H-B)*B^r at add
  omega

theorem room {H B L : ℕ} (pos : 0<H) (b : B≤H) (len : 0<L) (fraction : H≤L*(H-B)) (n : ℕ) :
    2^n*B^(L*(n+1))<H^(L*(n+1)) := by
  by_cases zero : B=0
  · subst B
    have exp : L*(n+1)≠0 := by positivity
    simp [zero_pow exp,pos]
  have block:=Nat.pow_le_pow_left (halfBlock b len fraction) (n+1)
  rw [mul_pow,←pow_mul,←pow_mul] at block
  apply lt_of_lt_of_le _ block
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero zero) _)
  rw [pow_succ];have p : 0<2^n := by positivity
  omega
end SparseColor

namespace SparseColor
open scoped Classical
abbrev Hash (n d : ℕ) := Fin n→Fin d
def separates {n d} (S : Finset (Fin n)) (h : Hash n d) := Set.InjOn h (↑S)

theorem countGood {n d} (S : Finset (Fin n)) (sz : S.card=d) :
    d.factorial*d^(n-d)≤Fintype.card {h : Hash n d // separates S h} := by
  classical
  let e : S≃Fin d := Fintype.equivFinOfCardEq (by simpa using sz)
  let Z:={i : Fin n // i∉S}
  let make (p : Equiv.Perm (Fin d) × (Z→Fin d)) (i : Fin n) : Fin d :=
    if v : i∈S then p.1 (e ⟨i,v⟩) else p.2 ⟨i,v⟩
  have good p : separates S (make p) := by
    intro a ha b hb eq
    change a∈S at ha;change b∈S at hb
    simp only [make,dif_pos ha,dif_pos hb] at eq
    exact congrArg Subtype.val (e.injective (p.1.injective eq))
  let mk (p : Equiv.Perm (Fin d) × (Z→Fin d)) : {h : Hash n d // separates S h} := ⟨make p,good p⟩
  have inject : Function.Injective mk := by
    intro p q eq
    have same : make p=make q := congrArg Subtype.val eq
    apply Prod.ext
    · apply Equiv.ext;intro j
      obtain ⟨⟨i,m⟩,rfl⟩:=e.surjective j
      simpa [make,m] using congrFun same i
    · funext i
      simpa [make,i.property] using congrFun same i.val
  have bound:=Fintype.card_le_of_injective _ inject
  have cardZ : Fintype.card Z=n-d := by
    change Fintype.card {i : Fin n // ¬i∈S}=n-d
    rw [Fintype.card_subtype_compl]
    simpa using congrArg (fun x=>n-x) sz
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_perm,cardZ] using bound

theorem countBadLists {n d t} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun h : Fin t→Hash n d=>∀ j,¬separates S (h j))).card=
    (Fintype.card {h : Hash n d // ¬separates S h})^t := by
  classical
  let p (h : Fin t→Hash n d):=∀ j,¬separates S (h j)
  let e : {h : Fin t→Hash n d // p h} ≃ (Fin t→{h : Hash n d // ¬separates S h}) :=
    ⟨fun h j=>⟨h.val j,h.property j⟩,fun g=>⟨fun j=>(g j).val,fun j=>(g j).property⟩,fun _=>rfl,fun _=>rfl⟩
  rw [←Fintype.card_subtype]
  simpa only [Fintype.card_fun,Fintype.card_fin] using Fintype.card_congr e

theorem family {n d : ℕ} (hd : 0<d) (dn : d≤n) :
    ∃ H : Fin (3^d*(n+1))→Hash n d,∀ S : Finset (Fin n),S.card≤d → ∃ j,separates S (H j) := by
  classical
  let l:=3^d
  let total:=d^n
  let good:=d.factorial*d^(n-d)
  let cap:=total-good
  let t:=l*(n+1)
  let T:=(Finset.univ : Finset (Fin n)).powersetCard d
  have exactSets : ∃ H : Fin t→Hash n d,∀ S∈T,∃ j,separates S (H j) := by
    by_contra! none
    let bad (S : Finset (Fin n)) := Finset.univ.filter (fun h : Fin t→Hash n d=>∀ j,¬separates S (h j))
    have cover : Finset.univ⊆T.biUnion bad := by
      intro h _;obtain ⟨S,m,abs⟩:=none h
      exact Finset.mem_biUnion.mpr ⟨S,m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,abs⟩⟩
    have each (S) (m : S∈T) : (bad S).card≤cap^t := by
      have sz:=(Finset.mem_powersetCard.mp m).2
      have a:=countGood S sz
      dsimp [bad];rw [countBadLists,Fintype.card_subtype_compl,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      exact Nat.pow_le_pow_left (Nat.sub_le_sub_left a _) t
    have count:=((Finset.card_le_card cover).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum each)
    have cardT : T.card≤2^n := by
      calc
        T.card≤(Finset.univ : Finset (Finset (Fin n))).card := Finset.card_le_card (Finset.subset_univ _)
        _=2^n := by simp
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Finset.sum_const,smul_eq_mul] at count
    have noRoom : total^t≤2^n*cap^t := count.trans (Nat.mul_le_mul_right _ cardT)
    have gsize : good≤total := by
      dsimp [good,total]
      calc
        d.factorial*d^(n-d) ≤ d^d*d^(n-d) := Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)
        _ = d^n := by rw [←pow_add,Nat.add_sub_of_le dn]
    have frac : total≤l*(total-cap) := by
      have eq : total-cap=good := by dsimp [cap];omega
      rw [eq];dsimp [total,l,good]
      calc
        d^n = d^d*d^(n-d) := by rw [←pow_add,Nat.add_sub_of_le dn]
        _ ≤ (3^d*d.factorial)*d^(n-d) := Nat.mul_le_mul_right _ (factorialShare d)
        _ = _ := by ring
    exact (room (show 0<total from pow_pos hd _) (Nat.sub_le _ _) (show 0<l by positivity) frac n).not_ge noRoom
  obtain ⟨H,all⟩:=exactSets
  refine ⟨H,fun S small=>?_⟩
  obtain ⟨U,sub,_,sz⟩:=Finset.exists_subsuperset_card_eq (Finset.subset_univ S) small (by simpa using dn)
  obtain ⟨j,yes⟩:=all U (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩)
  exact ⟨j,yes.mono (by exact sub)⟩
end SparseColor

namespace SparseColor
open BandTransfer
open scoped Classical
def gather {X : Type*} (andOp : Bool) (L : List (Sig X)) : Sig X :=
  L.foldr (combine andOp) (if andOp then one else zero)

theorem gatherOr {X : Type*} (L : List (Sig X)) (x : X) : gather false L x=true ↔ ∃ a∈L,a x=true := by
  induction L with
  | nil => simp [gather,zero]
  | cons a L ih => change (a x || gather false L x)=true ↔ _;simp [ih]

theorem gatherAnd {X : Type*} (L : List (Sig X)) (x : X) : gather true L x=true ↔ ∀ a∈L,a x=true := by
  induction L with
  | nil => simp [gather,one]
  | cons a L ih => change (a x && gather true L x)=true ↔ _;simp [ih]

theorem gatherBuilt {X : Type*} {A : List (Sig X)} (z : zero∈A) (o : one∈A)
    (op : Bool) (L : List (Sig X)) (sub : L⊆A) : Built A L.length [gather op L] := by
  induction L with
  | nil => cases op <;> apply Built.free <;> simpa [gather] using (by assumption : _∈A)
  | cons a L ih =>
    have prior:=ih (List.cons_subset.mp sub).2
    exact prior.seq (Built.gate op (List.mem_append_right _ ((List.cons_subset.mp sub).1)) (List.mem_append_left _ (List.mem_singleton_self (gather op L))))

theorem flattenOne {α β : Type*} (L : List α) (f : α→β) : L.flatMap (fun a=>[f a])=L.map f := by
  induction L with
  | nil => rfl
  | cons a b ih => simp [ih]

def readAny {n} (P : Fin n→Bool) : Sig (Input n) :=
  gather false (((List.finRange n).filter P).map input)

theorem readAnyIff {n} (P : Fin n→Bool) (x : Input n) :
    readAny P x=true ↔ ∃ i,P i=true ∧ x i=true := by
  simp [readAny,gatherOr,input]

theorem readAnyBuilt {n} (P : Fin n→Bool) : Built (basis n) n [readAny P] := by
  let L:=(List.finRange n).filter P
  have sub : L.map input⊆basis n := fun _ mem=>by obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem;exact inputMem i
  apply (gatherBuilt (zeroMem n) (oneMem n) false _ sub).cost
  simpa [L] using List.length_filter_le P (List.finRange n)

def peer {n m} (h : Hash n m) (i : Fin n) := readAny (fun j=>decide (j≠i ∧ h j=h i))
def seen {n m} (h : Hash n m) (v : Fin m) := readAny (fun j=>decide (h j=v))
def collision {n m} (h : Hash n m) := gather false ((List.finRange n).map (fun i=>combine true (input i) (peer h i)))
def colors {n m} (h : Hash n m) (x : Input n) := (ones x).image h
noncomputable def guard {n m} (h : Hash n m) (S : Finset (Fin m)) :=
  gather true (S.toList.map (seen h))

theorem seenIff {n m} (h : Hash n m) (x : Input n) (v) :
    seen h v x=true ↔ v∈colors h x := by
  simp only [seen,readAnyIff,decide_eq_true_eq,colors,Finset.mem_image,memOnes];tauto
theorem guardIff {n m} (h : Hash n m) (S : Finset (Fin m)) (x : Input n) :
    guard h S x=true ↔ S⊆colors h x := by
  simp [guard,gatherAnd,seenIff,Finset.subset_iff]
theorem collisionIff {n m} (h : Hash n m) (x : Input n) :
    collision h x=true ↔ ¬separates (ones x) h := by
  simp only [collision,gatherOr,List.mem_map,List.mem_finRange,true_and,exists_exists_eq_and,
    combine,Bool.true_eq,↓reduceIte,Bool.and_eq_true,input,peer,readAnyIff,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,⟨ne,eq⟩,hj⟩ inj
    exact ne (inj (memOnes.mpr hj) (memOnes.mpr hi) eq)
  · intro no
    change ¬(∀ ⦃a : Fin n⦄,a∈ones x → ∀ ⦃b : Fin n⦄,b∈ones x → h a=h b → a=b) at no
    push Not at no
    obtain ⟨a,ha,b,hb,eq,ne⟩:=no
    exact ⟨b,memOnes.mp hb,a,⟨ne,eq⟩,memOnes.mp ha⟩

theorem collisionBuilt {n m} (h : Hash n m) : Built (basis n) (n^2+2*n) [collision h] := by
  let L:=List.finRange n
  let term (i : Fin n):=combine true (input i) (peer h i)
  have bit (i : Fin n) : Built (basis n) (n+1) [term i] := by
    have p : Built (basis n) n [peer h i] := readAnyBuilt _
    exact p.seq (Built.gate true (List.mem_append_right _ (inputMem i)) (List.mem_append_left _ (List.mem_singleton_self _)))
  have pre:=Built.collect L (fun i=>[term i]) (fun i _=>bit i)
  have pre' : Built (basis n) (n*(n+1)) (L.map term) := by simpa [L,flattenOne] using pre
  let A:=L.map term++basis n
  have step:=gatherBuilt (A:=A) (List.mem_append_right _ (zeroMem n)) (List.mem_append_right _ (oneMem n))
    false (L.map term) (List.subset_append_left ..)
  apply (pre'.seq step).cost
  simp [L];ring_nf;omega

theorem guardBuilt {n m} (h : Hash n m) (S : Finset (Fin m)) : Built (basis n) (m*(n+1)) [guard h S] := by
  let L:=S.toList
  have pre:=Built.collect L (fun v=>[seen h v]) (fun v _=>readAnyBuilt _)
  have pre' : Built (basis n) (L.length*n) (L.map (seen h)) := by simpa only [flattenOne] using pre
  let A:=L.map (seen h)++basis n
  have step:=gatherBuilt (A:=A) (List.mem_append_right _ (zeroMem n)) (List.mem_append_right _ (oneMem n))
    true (L.map (seen h)) (List.subset_append_left ..)
  apply (pre'.seq step).cost
  have sm : S.card≤m := by simpa using Finset.card_le_univ S
  simp only [L,List.length_map,Finset.length_toList]
  calc
    S.card*n+S.card = S.card*(n+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ sm
end SparseColor

namespace SparseColor
open BandTransfer PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
variable {n m : ℕ}
def portion (h : Hash n m) (S : Finset (Fin m)) (x : Input n) (i) := if h i∈S then x i else false
def literals (h : Hash n m) (S : Finset (Fin m)) (i : Fin n) : Rail (Input n) :=
  if h i∈S then (input i,peer h i) else (zero,one)

theorem peerRight (h : Hash n m) (x : Input n) (inj : separates (ones x) h) {i : Fin n} (present : h i∈colors h x) :
    peer h i x= !x i := by
  obtain ⟨j,jm,eq⟩:=Finset.mem_image.mp present
  have yes:=memOnes.mp jm
  cases bit : x i with
  | false =>
    apply (readAnyIff ..).mpr
    have different : j≠i := by rintro rfl;rw [bit] at yes;contradiction
    exact ⟨j,decide_eq_true ⟨different,eq⟩,yes⟩
  | true =>
    apply Bool.eq_false_iff.mpr
    intro on
    obtain ⟨a,info,hot⟩:=(readAnyIff ..).mp on
    obtain ⟨ane,aeq⟩:=of_decide_eq_true info
    exact ane (inj (memOnes.mpr hot) (memOnes.mpr bit) aeq)

theorem litRight (h : Hash n m) (S : Finset (Fin m)) (x : Input n)
    (proper : separates (ones x) h) (has : S⊆colors h x) (i) :
    ((literals h S i).1 x,(literals h S i).2 x)=(portion h S x i,!(portion h S x i)) := by
  by_cases mem : h i∈S
  · simp [literals,portion,input,mem,peerRight h x proper (has mem)]
  · simp [literals,portion,zero,one,mem]

theorem simulated (h : Hash n m) (S : Finset (Fin m)) (x : Input n) (C : Circuit) (legal : FanInTwo C)
    (proper : separates (ones x) h) (has : S⊆colors h x) :
    shadow C (literals h S) x=C.eval (List.ofFn (portion h S x)) := by
  have raw (up : Bool) (i : Fin n) : good up x (literals h S i) (portion h S x i) := by
    obtain ⟨a,b⟩:=Prod.mk.inj (litRight h S x proper has i)
    cases up <;> simp [good,BandTransfer.cmp,a,b]
  cases out : C.eval (List.ofFn (portion h S x)) with
  | true => exact shadowCompare true x C legal _ _ (raw true) out
  | false => exact shadowCompare false x C legal _ _ (raw false) out

theorem portionLe (h : Hash n m) (S : Finset (Fin m)) (x : Input n) : ∀ i,portion h S x i=true → x i=true := by
  intro i on;by_cases mem : h i∈S <;> simp_all [portion]
theorem portionOnes (h : Hash n m) (S : Finset (Fin m)) (x : Input n) : ones (portion h S x)⊆ones x :=
  fun a mem=>memOnes.mpr (portionLe h S x a (memOnes.mp mem))
theorem whole (h : Hash n m) (x : Input n) : portion h (colors h x) x=x := by
  funext i
  cases hi : x i with
  | false => simp [portion,hi]
  | true => simp [portion,Finset.mem_image_of_mem h (memOnes.mpr hi),hi,colors]

noncomputable def piece (h : Hash n m) (S : Finset (Fin m)) (F V : Circuit) : Sig (Input n) :=
  combine true (guard h S) (combine true (shadow F (literals h S)) (shadow V (literals h S)))
theorem pieceBuilt (h : Hash n m) (S : Finset (Fin m)) (F V : Circuit)
    (fl : FanInTwo F) (vl : FanInTwo V) {g c} (fg : F.size≤g) (vc : V.size≤c) :
    Built (basis n) (m*(n+1)+n^2+2*(g+c)+2) [piece h S F V] := by
  let L:=List.finRange n
  let N:=L.map (peer h)
  have np : Built (basis n) (n*n) N := by
    simpa only [flattenOne,L,List.length_finRange,N] using Built.collect L (fun i=>[peer h i]) (fun i _=>readAnyBuilt _)
  have prep:=(guardBuilt h S).combine np
  let A:=([guard h S]++N)++basis n
  have raw : basis n⊆A:=List.subset_append_right ..
  have ready (i) : (literals h S i).1∈A ∧ (literals h S i).2∈A := by
    by_cases mem : h i∈S
    · simp only [literals,mem,if_pos]
      refine ⟨raw (inputMem i),List.mem_append_left _ (List.mem_append_right _ ?_)⟩
      exact List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    · simp only [literals,mem,if_neg];exact ⟨raw (zeroMem n),raw (oneMem n)⟩
  have f:=(shadowBuilt (raw (zeroMem n)) (raw (oneMem n)) F fl _ ready).cost (Nat.mul_le_mul_left 2 fg)
  have v:=(shadowBuilt (raw (zeroMem n)) (raw (oneMem n)) V vl _ ready).cost (Nat.mul_le_mul_left 2 vc)
  have fv:=f.combine v
  let B:=([shadow F (literals h S)]++[shadow V (literals h S)])++A
  have yes:=Built.gate (A:=B) true (a:=shadow F (literals h S)) (b:=shadow V (literals h S)) (by simp [B]) (by simp [B])
  have gmem : guard h S∈B := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_singleton_self _)))
  have out:=yes.seq (Built.gate true (List.mem_append_right _ gmem) (List.mem_append_left _ (List.mem_singleton_self _)))
  apply (prep.seq (fv.seq out)).cost
  ring_nf;omega
end SparseColor

namespace SparseColor
open BandTransfer PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open scoped Classical
variable {n m D : ℕ}
noncomputable def masks (m : ℕ) : List (Finset (Fin m)) := Finset.univ.toList
theorem maskList (m : ℕ) : (masks m).length=2^m := by simp [masks]
noncomputable def node (h : Hash n m) (F V : Circuit) : Sig (Input n) :=
  combine false (collision h) (gather false ((masks m).map (fun S=>piece h S F V)))

theorem nodeBuilt (h : Hash n m) (F V : Circuit) (fl : FanInTwo F) (vl : FanInTwo V)
    {g c} (fg : F.size≤g) (vc : V.size≤c) :
    Built (basis n) (3*n^2+2^m*(m*(n+1)+n^2+2*(g+c)+3)+1) [node h F V] := by
  let price:=m*(n+1)+n^2+2*(g+c)+2
  let L:=(masks m).map (fun S=>piece h S F V)
  have pieces:=Built.collect (masks m) (fun S=>[piece h S F V]) (fun S _=>pieceBuilt h S F V fl vl fg vc)
  have pre : Built (basis n) (2^m*price) L := by simpa only [flattenOne,maskList] using pieces
  let A:=L++basis n
  have agg:=gatherBuilt (A:=A) (List.mem_append_right _ (zeroMem n)) (List.mem_append_right _ (oneMem n))
    false L (List.subset_append_left ..)
  have len : L.length=2^m := by simp [L,maskList]
  have pair:=(collisionBuilt h).combine (pre.seq agg)
  have gate:=Built.gate (A:=([collision h]++[gather false L])++basis n) false
    (a:=collision h) (b:=gather false L) (by simp) (by simp)
  apply (pair.seq gate).cost
  rw [len];dsimp [price]
  have small : n≤n^2 := Nat.le_self_pow (by decide : 2≠0) n
  nlinarith only [small]

def promiseMono (f live : Sig (Input n)) (D : ℕ) :=
  ∀ x y,(ones x).card≤D → live x=true → (ones y).card≤D → live y=true →
    (∀ i,x i=true → y i=true) → f x=true → f y=true

theorem nodePositive {f live : Sig (Input n)} {F V : Circuit} (fl : FanInTwo F) (vl : FanInTwo V)
    (fc : ∀ x,F.eval (List.ofFn x)=f x) (vc : ∀ x,V.eval (List.ofFn x)=live x)
    (h : Hash n m) (x : Input n) (fx : f x=true) (on : live x=true) : node h F V x=true := by
  by_cases proper : separates (ones x) h
  · apply Bool.or_eq_true_iff.mpr;right
    apply (gatherOr ..).mpr
    let S:=colors h x
    have ready : S⊆colors h x := Finset.Subset.rfl
    refine ⟨piece h S F V,List.mem_map.mpr ⟨S,by simp [masks],rfl⟩,?_⟩
    have gw:=(guardIff h S x).mpr ready
    have self : portion h S x=x := whole h x
    simp [piece,combine,gw,simulated h S x F fl proper ready,simulated h S x V vl proper ready,self,fc,vc,fx,on]
  · exact Bool.or_eq_true_iff.mpr (Or.inl ((collisionIff h x).mpr proper))

theorem nodeNegative {f live : Sig (Input n)} {F V : Circuit} (fl : FanInTwo F) (vl : FanInTwo V)
    (fc : ∀ x,F.eval (List.ofFn x)=f x) (vc : ∀ x,V.eval (List.ofFn x)=live x)
    (mono : promiseMono f live D) (h : Hash n m) (x : Input n) (proper : separates (ones x) h)
    (weight : (ones x).card≤D) (on : live x=true) (fx : f x=false) : node h F V x=false := by
  apply Bool.eq_false_iff.mpr;intro hot
  rcases Bool.or_eq_true_iff.mp hot with collisionOn|accepted
  · exact (collisionIff h x).mp collisionOn proper
  obtain ⟨p,pm,pt⟩:=(gatherOr ..).mp accepted
  obtain ⟨S,_,rfl⟩:=List.mem_map.mp pm
  obtain ⟨g,fg⟩:=Bool.and_eq_true_iff.mp pt
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp fg
  have inc:=(guardIff h S x).mp g
  rw [simulated h S x F fl proper inc,fc] at a
  rw [simulated h S x V vl proper inc,vc] at b
  have small:=(Finset.card_le_card (portionOnes h S x)).trans weight
  have yes:=mono _ x small b weight on (portionLe h S x) a
  exact Bool.noConfusion (fx.symm.trans yes)
end SparseColor

end PEqualNP.Outside.L_lib_3433_aux

open PEqualNP.Outside.L_lib_3433_aux PEqualNP.Outside.L_lib_3433_aux.BandTransfer PEqualNP.Outside.L_lib_3433_aux.SparseColor

theorem PEqualNP.Outside.L_lib_3433 : ∀ (n D g c : ℕ) (f live : (Fin n → Bool) → Bool), D ≤ n →
  (∀ x y : Fin n → Bool, (Finset.univ.filter (fun i => x i = true)).card ≤ D → live x = true → (Finset.univ.filter (fun i => y i = true)).card ≤ D → live y = true →
    (∀ i, x i = true → y i = true) → f x = true → f y = true) →
  PEqualNP.MetaComplexity.HasCircuitSize n f g → PEqualNP.MetaComplexity.HasCircuitSize n live c →
  ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧
    C.size ≤ 3 ^ D * (n + 1) * (3 * n ^ 2 + 2 ^ (max 1 D) * ((max 1 D) * (n + 1) + n ^ 2 + 2 * (g + c + 2) + 2) + 2) ∧
    ∀ x : Fin n → Bool, (Finset.univ.filter (fun i => x i = true)).card ≤ D → live x = true → C.eval (List.ofFn x) = f x := by
  classical
  intro n D g c f live dn mono fs ls
  obtain ⟨F,fl,fg,fc⟩:=fs
  obtain ⟨V,vl,vc,ve⟩:=ls
  let m:=max 1 D
  let t:=3^D*(n+1)
  have enough : ∃ H : Fin t→Hash n m,∀ S : Finset (Fin n),S.card≤D → ∃ j,SparseColor.separates S (H j) := by
    by_cases dz : D=0
    · subst D
      have mt : 0<m := by simp [m]
      have tt : 0<t := by simp [t]
      refine ⟨fun _ _=>⟨0,mt⟩,fun S sm=>⟨⟨0,tt⟩,?_⟩⟩
      obtain rfl : S=∅ := Finset.card_eq_zero.mp (by omega)
      simp [SparseColor.separates]
    · have dm : m=D := max_eq_right (by omega)
      rw [dm];exact family (by omega) dn
  obtain ⟨H,covers⟩:=enough
  let price:=3*n^2+2^m*(m*(n+1)+n^2+2*(g+c)+3)+1
  let L:=(List.finRange t).map (fun i=>node (H i) F V)
  have build:=Built.collect (List.finRange t) (fun i=>[node (H i) F V]) (fun i _=>nodeBuilt _ _ _ fl vl fg vc)
  have pre : Built (basis n) (t*price) L := by simpa only [flattenOne,List.length_finRange] using build
  have step:=gatherBuilt (A:=L++basis n) (List.mem_append_right _ (zeroMem n)) (List.mem_append_right _ (oneMem n))
    true L (List.subset_append_left ..)
  obtain ⟨C,legal,size,correct⟩:=toCircuit (pre.seq step)
  refine ⟨C,legal,?_,?_⟩
  · have len : L.length=t := by simp [L]
    rw [len] at size
    have mt : 1≤t := by change 0<3^D*(n+1);positivity
    have pos : 1≤2^m := Nat.one_le_pow m _ (by decide)
    have slack : 2≤t*(2^m*3) := by nlinarith only [Nat.mul_le_mul mt pos,mt,pos]
    change C.size≤t*(3*n^2+2^m*(m*(n+1)+n^2+2*(g+c+2)+2)+2)
    dsimp [price] at size
    nlinarith only [size,slack]
  · intro x weight valid
    rw [correct]
    cases fx : f x with
    | true =>
      apply (gatherAnd L x).mpr
      intro a mem;obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
      exact nodePositive fl vl fc ve (H i) x fx valid
    | false =>
      apply Bool.eq_false_iff.mpr;intro yes
      obtain ⟨i,proper⟩:=covers (ones x) weight
      have on:=(gatherAnd L x).mp yes _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
      have off:=nodeNegative (D:=D) fl vl fc ve mono (H i) x proper weight valid fx
      exact Bool.noConfusion (off.symm.trans on)
