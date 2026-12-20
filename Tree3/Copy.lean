import Tree3.BinCode
namespace Tree3.Binary
open Comb RT Grid

variable {c : Color} {r p j : Nat} {l : List RT} {t : RT}

theorem factor_pos (r : Nat) : 1 ≤ factor r := by
  unfold factor; have := Nat.two_pow_pos (4*r); omega

def Codec.batch (E : Codec c r) (t : RT) := (List.range (factor r)).map (E.copy t)

theorem Codec.batch_len (E : Codec c r) (t : RT) : (E.batch t).length = factor r := by
  simp [batch]

theorem Codec.batch_mem {E : Codec c r} {x : RT} (h : x ∈ E.batch t) :
    ∃ i, i < factor r ∧ E.copy t i = x := by
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp h
  exact ⟨i,List.mem_range.mp hi,eq⟩

theorem Codec.batch_run (E : Codec c r) (ht : ¬ Tall r t)
    (hp : factor r * sz t + 4*factor r ≤ j) : Run sz Emb j (E.batch t) := by
  apply Run.iff_indices.mpr
  constructor
  · intro i hi
    obtain ⟨k,hk,eq⟩ := batch_mem (E := E) (t := t) (List.getElem_mem hi)
    rw [← eq]
    exact Nat.le_trans (E.copy_size ht (Nat.le_of_lt hk)) (by omega)
  · rw [List.pairwise_iff_getElem]
    intro i k hi hk lt e
    simp only [batch,List.getElem_map,List.getElem_range] at e
    rw [batch_len] at hi hk
    have := (E.copy_reflect ht ht (Nat.le_of_lt hi) (Nat.le_of_lt hk) e).1
    omega

theorem Codec.batches (E : Codec c r) (h : Run sz Emb p l) (light : Light r l)
    (hp : factor r * p + 4*factor r ≤ j) :
    ∃ m, Run sz Emb j m ∧ m.length = factor r*l.length ∧ All (Pure c) m ∧
      ∀ y ∈ m, ∃ t ∈ l, ∃ i, i < factor r ∧ E.copy t i = y := by
  induction h generalizing j with
  | nil => exact ⟨[],.nil,by simp [All]⟩
  | @cons p t l ct avoid _ ih =>
    have lt := light t (by simp)
    have ht : Run sz Emb j (E.batch t) :=
      E.batch_run lt (by have := Nat.mul_le_mul_left (factor r) ct; omega)
    have light' : Light r l := fun _ hy => light _ (List.mem_cons_of_mem _ hy)
    obtain ⟨m,hm,len,all,mem⟩ := ih light' (j := j+(E.batch t).length)
      (by rw [Nat.mul_add,Nat.mul_one,batch_len]; omega)
    refine ⟨E.batch t++m,ht.append hm ?_,?_,?_,?_⟩
    · intro a ha y hy e
      obtain ⟨i,hi,rfl⟩ := batch_mem ha
      obtain ⟨z,hz,k,hk,rfl⟩ := mem _ hy
      exact avoid _ hz (E.copy_reflect lt (light' _ hz) (Nat.le_of_lt hi) (Nat.le_of_lt hk) e).2
    · rw [List.length_append,len,batch_len,List.length_cons,Nat.mul_succ,Nat.add_comm]
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · obtain ⟨i,_,rfl⟩ := batch_mem hy
        exact E.copy_pure lt i
      · exact all _ hy
    · intro y hy
      rcases List.mem_append.mp hy with hy|hy
      · exact ⟨t,by simp,batch_mem hy⟩
      · obtain ⟨z,hz,rest⟩ := mem y hy
        exact ⟨z,List.mem_cons_of_mem _ hz,rest⟩

theorem copy_contradiction {N : Nat} {v : List RT} (hn : IsTREE3 N)
    (h : Run sz Emb (p+1) l) (light : Light r l) (len : N = p+l.length)
    (run : Run sz Emb 1 v) (free : ∀ x ∈ v, ¬ Pure c x)
    (large : factor r * (p+5) ≤ 1+v.length) : False := by
  obtain ⟨E⟩ := codec_exists c r
  have space : factor r * (p+1) + 4*factor r ≤ 1+v.length := by
    rw [Nat.mul_add] at large ⊢; omega
  obtain ⟨m,hm,lm,pm,_⟩ := E.batches h light space
  have both := run.append hm (fun x hx y hy e => free _ hx ((pm _ hy).down e))
  have := hn.bound both
  rw [List.length_append,lm] at this
  have h1 := Nat.mul_le_mul_right (p+5) (factor_pos r)
  have h2 := Nat.mul_le_mul_right l.length (factor_pos r)
  rw [Nat.one_mul] at h1 h2
  omega

theorem factor_bound (p : Nat) (hp : 1 ≤ p) :
    factor (3*p)*(p+5) ≤ 2^(13*p+10) := by
  have e : 100*(p+5) ≤ 2^(p+10) := by
    rw [Nat.pow_add]; have : p < 2^p := Nat.lt_two_pow_self; omega
  unfold factor
  rw [show 13*p+10 = 4*(3*p)+(p+10) by omega,Nat.pow_add,
    Nat.mul_comm 100,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ e

theorem small_factor (p : Nat) (hp : 1 ≤ p) (small : p < 10^16) :
    factor (3*p)*(p+5) ≤ tower 6 := by
  apply Nat.le_trans (factor_bound p hp)
  rw [tower]
  apply exp_mono
  have e : 2^60 ≤ tower 5 := exp_mono (show 60 ≤ tower 4 by decide)
  omega

theorem large_factor (p : Nat) (hp : 10^16 ≤ p) :
    factor (3*p)*(p+5) ≤ 2^(p^3) := by
  apply Nat.le_trans (factor_bound p (by omega))
  apply exp_mono
  have h1 := Nat.mul_le_mul_left p (show 23 ≤ p by omega)
  have h2 := Nat.mul_le_mul_left (p*p) (show 1 ≤ p by omega)
  rw [Nat.mul_one] at h2
  rw [Nat.pow_succ,Nat.pow_two]; omega

end Tree3.Binary
