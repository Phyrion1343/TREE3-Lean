import Tree3.Tags
namespace Tree3.Comb
open RT Records

def World (c : Color) (t : RT) := ∃ d, Fig c d t
theorem world_down {c : Color} {t y : RT} (h : World c y) (e : Emb t y) : World c t := by
  obtain ⟨d,hd⟩ := h
  exact ⟨_,hd.down e⟩

theorem three_world (c : Color) (i : Nat) (x : Grid.Pt) : World c (three c i x) :=
  ⟨3,Fig.wrapped _ (.left (K_fig (.inl ⟨_,rfl⟩)))⟩

theorem K_world {c : Color} {t : RT} (ht : K c t) : World c t := ⟨2,K_fig ht⟩

/-- An extra terminal fork gives a uniform encoding even for the empty word. -/
def spindle (c : Color) : List Nat → RT
  | [] => leaf c
  | j::js => wrap c j (fork c (spindle c js))

theorem spindle_fig (c : Color) (l : List Nat) : Fig c l.length (spindle c l) := by
  induction l with
  | nil => exact .tip
  | cons _ _ ih => exact Fig.wrapped _ (.left ih)

theorem spindle_size (c : Color) (l : List Nat) :
    sz (spindle c l) = 1+2*l.length+l.sum := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [spindle,size_wrap,size_fork,ih,List.length_cons,List.sum_cons]; omega

theorem fork_depth {c : Color} {t : RT} {d : Nat} (h : Fig c d (fork c t)) :
    0 < d ∧ Fig c (d-1) t := by
  cases h with
  | left h => exact ⟨by omega,h⟩
  | right h => exact ⟨by omega,.tip⟩

theorem spindle_depth {c : Color} {d : Nat} {l : List Nat}
    (h : Fig c d (spindle c l)) : l.length ≤ d := by
  induction l generalizing d with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    obtain ⟨pos,sub⟩ := fork_depth (h.down (sub_wrap c i (fork c (spindle c l))))
    have := ih sub
    rw [List.length_cons]; omega

theorem spindle_leaf (c : Color) (l : List Nat) : Emb (leaf c) (spindle c l) := by
  cases l with
  | nil => exact .refl _
  | cons i l => exact (leaf_node _ _).trans (sub_wrap c i (fork c (spindle c l)))

theorem spindle_cons {c : Color} {i j : Nat} {l m : List Nat} (len : l.length = m.length) :
    Emb (spindle c (i::l)) (spindle c (j::m)) ↔ i ≤ j ∧ Emb (spindle c l) (spindle c m) := by
  have no : ¬ Emb (fork c (spindle c l)) (spindle c m) := by
    intro h
    obtain ⟨pos,sub⟩ := fork_depth ((spindle_fig _ _).down h)
    have := spindle_depth sub
    omega
  rw [spindle,spindle,cancel_gap (spindle_leaf _ _) no]

end Tree3.Comb

namespace Tree3.Records
open Comb

variable {d : Nat}
def Code.word (C : Code d) (t : RT) : List (Fin d) → List Nat
  | [] => []
  | j::l => (C.bit t j).toNat :: (1-(C.bit t j).toNat) :: C.val t j :: C.word t l

def Code.encode (C : Code d) (c : Color) (t : RT) := spindle c (C.word t (List.finRange d))

def Code.Budget (C : Code d) (P : Class) :=
  ∀ t, P t → ((List.finRange d).map (C.val t)).sum ≤ sz t

theorem Code.word_len (C : Code d) (t : RT) (l : List (Fin d)) :
    (C.word t l).length = 3*l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp only [Code.word,List.length_cons,ih]; omega

theorem Code.word_sum (C : Code d) (t : RT) (l : List (Fin d)) :
    (C.word t l).sum = l.length+(l.map (C.val t)).sum := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [Code.word,List.sum_cons,ih,List.length_cons,List.map_cons]
    cases C.bit t j <;> simp [Bool.toNat] <;> omega

theorem Code.reflect_word {C : Code d} {c : Color} {s t : RT} {l : List (Fin d)}
    (he : Emb (spindle c (C.word s l)) (spindle c (C.word t l))) :
    ∀ j ∈ l, C.bit s j = C.bit t j ∧ C.val s j ≤ C.val t j := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have len : (C.word s l).length = (C.word t l).length := by rw [word_len,word_len]
    rw [word,word,spindle_cons (by simp [len]),spindle_cons (by simp [len]),
        spindle_cons len] at he
    obtain ⟨a,b,le,tail⟩ := he
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact ⟨by cases es : C.bit s k <;> cases et : C.bit t k <;>
          simp [es,et,Bool.toNat] at a b ⊢,le⟩
    · exact ih tail k hk

theorem Code.reflect {P : Class} {C : Code d} (hc : C.Valid P) {c : Color} {s t : RT}
    (hs : P s) (ht : P t) (he : Emb (C.encode c s) (C.encode c t)) : Emb s t := by
  have e (j) := C.reflect_word he j (List.mem_finRange j)
  exact hc.embed s hs t ht (funext fun j => (e j).1) (fun j => (e j).2)

theorem Code.cost {P : Class} {C : Code d} (hc : C.Budget P) {c : Color} {t : RT}
    (ht : P t) : sz (C.encode c t) ≤ sz t+7*d+1 := by
  rw [encode,spindle_size,word_len,word_sum,List.length_finRange]
  have := hc _ ht; omega

theorem Code.world (C : Code d) (c : Color) (t : RT) : World c (C.encode c t) :=
  ⟨_,spindle_fig _ _⟩

end Tree3.Records
