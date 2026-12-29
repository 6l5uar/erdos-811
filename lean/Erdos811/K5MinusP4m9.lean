import Erdos811.K5MinusP4Ge8Core

/-! # `K_5 - (P_3 ⊔ K_2)` Pure-Kernel Certificate (m = 9, t₀ = 1, 8 five-value cuts) -/

namespace Erdos811.K5MinusP4Ge8

open Finset
open scoped BigOperators
open Erdos811
open Erdos811.K4Ge9

private def yRow_k5p4_m9 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨(-2425 : ℤ), (-5000 : ℤ), 0, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4992, 5000, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 4992, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4982, 4990, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 4936, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4992, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4982, 4990, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 4936, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 4982, 4990, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4986, 4825, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4988, 4971, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4936, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4988, 4971, 0, 0, 0⟩
          | 2 => some ⟨5000, 4988, 5000, 4971, 0, 0, 0⟩
          | 3 => some ⟨5000, 4838, 4838, 4838, 4757, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4988, 4995, 0, 0, 0, 0⟩
          | 1 => some ⟨4981, 5000, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4961, 4979, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4981, 5000, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4957, 4937, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4829, 4881, 4782, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4961, 4979, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4829, 4881, 4782, 0, 0, 0⟩
          | 2 => some ⟨5000, 4934, 5000, 4930, 0, 0, 0⟩
          | 3 => some ⟨5000, 4996, 4914, 4914, 4881, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4988, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4996, 0, 0, 0, 0⟩
          | 2 => some ⟨4963, 4953, 5000, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4996, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4956, 0, 0, 0, 0⟩
          | 2 => some ⟨4975, 4984, 4952, 5000, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4963, 4953, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4975, 4984, 4952, 5000, 0, 0, 0⟩
          | 2 => some ⟨5000, 4996, 4984, 4953, 0, 0, 0⟩
          | 3 => some ⟨4959, 5000, 4985, 4985, 4861, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4978, 4996, 0, 0, 0⟩
          | 1 => some ⟨4961, 5000, 4993, 4988, 0, 0, 0⟩
          | 2 => some ⟨4999, 4970, 5000, 4958, 0, 0, 0⟩
          | 3 => some ⟨4996, 4994, 4972, 5000, 4997, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4961, 5000, 4993, 4988, 0, 0, 0⟩
          | 1 => some ⟨4995, 5000, 4982, 4982, 0, 0, 0⟩
          | 2 => some ⟨4993, 4985, 5000, 4969, 0, 0, 0⟩
          | 3 => some ⟨5000, 4976, 4989, 4987, 4922, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4999, 4970, 5000, 4958, 0, 0, 0⟩
          | 1 => some ⟨4993, 4985, 5000, 4969, 0, 0, 0⟩
          | 2 => some ⟨4992, 5000, 4941, 5000, 0, 0, 0⟩
          | 3 => some ⟨5000, 4847, 4690, 4724, 4698, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4996, 4994, 4972, 5000, 4997, 0, 0⟩
          | 1 => some ⟨5000, 4976, 4989, 4987, 4922, 0, 0⟩
          | 2 => some ⟨5000, 4847, 4690, 4724, 4698, 0, 0⟩
          | 3 => some ⟨5000, 4895, 4899, 4981, 4875, 0, 0⟩
          | 4 => some ⟨5000, 4886, 4799, 4698, 4698, 4564, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | 1 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4988, 4995, 0, 0, 0, 0⟩
          | 1 => some ⟨4981, 5000, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4961, 4979, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4988, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4996, 0, 0, 0, 0⟩
          | 2 => some ⟨4963, 4953, 5000, 5000, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4978, 4996, 0, 0, 0⟩
          | 1 => some ⟨4961, 5000, 4993, 4988, 0, 0, 0⟩
          | 2 => some ⟨4999, 4970, 5000, 4958, 0, 0, 0⟩
          | 3 => some ⟨4996, 4994, 4972, 5000, 4997, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4981, 5000, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4957, 4937, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4829, 4881, 4782, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4996, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4956, 0, 0, 0, 0⟩
          | 2 => some ⟨4975, 4984, 4952, 5000, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4961, 5000, 4993, 4988, 0, 0, 0⟩
          | 1 => some ⟨4995, 5000, 4982, 4982, 0, 0, 0⟩
          | 2 => some ⟨4993, 4985, 5000, 4969, 0, 0, 0⟩
          | 3 => some ⟨5000, 4976, 4989, 4987, 4922, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4961, 4979, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4829, 4881, 4782, 0, 0, 0⟩
          | 2 => some ⟨5000, 4934, 5000, 4930, 0, 0, 0⟩
          | 3 => some ⟨5000, 4996, 4914, 4914, 4881, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4963, 4953, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4975, 4984, 4952, 5000, 0, 0, 0⟩
          | 2 => some ⟨5000, 4996, 4984, 4953, 0, 0, 0⟩
          | 3 => some ⟨4959, 5000, 4985, 4985, 4861, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4999, 4970, 5000, 4958, 0, 0, 0⟩
          | 1 => some ⟨4993, 4985, 5000, 4969, 0, 0, 0⟩
          | 2 => some ⟨4992, 5000, 4941, 5000, 0, 0, 0⟩
          | 3 => some ⟨5000, 4847, 4690, 4724, 4698, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4996, 4994, 5000, 4972, 4997, 0, 0⟩
          | 1 => some ⟨5000, 4976, 4987, 4989, 4922, 0, 0⟩
          | 2 => some ⟨5000, 4895, 4981, 4899, 4875, 0, 0⟩
          | 3 => some ⟨5000, 4847, 4724, 4690, 4698, 0, 0⟩
          | 4 => some ⟨5000, 4886, 4698, 4799, 4698, 4564, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4956, 0, 0, 0, 0⟩
          | 1 => some ⟨4957, 5000, 4937, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4995, 4982, 4982, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4996, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4981, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4961, 4993, 4988, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4984, 4975, 4952, 5000, 0, 0, 0⟩
          | 1 => some ⟨4829, 5000, 4881, 4782, 0, 0, 0⟩
          | 2 => some ⟨4985, 4993, 5000, 4969, 0, 0, 0⟩
          | 3 => some ⟨4976, 5000, 4987, 4989, 4922, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4996, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4981, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4961, 4993, 4988, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4988, 0, 0, 0, 0⟩
          | 1 => some ⟨4988, 5000, 4995, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4978, 4996, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4953, 4963, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4961, 5000, 4979, 5000, 0, 0, 0⟩
          | 2 => some ⟨4970, 4999, 5000, 4958, 0, 0, 0⟩
          | 3 => some ⟨4994, 4996, 5000, 4972, 4997, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4984, 4975, 4952, 5000, 0, 0, 0⟩
          | 1 => some ⟨4829, 5000, 4881, 4782, 0, 0, 0⟩
          | 2 => some ⟨4985, 4993, 5000, 4969, 0, 0, 0⟩
          | 3 => some ⟨4976, 5000, 4987, 4989, 4922, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4953, 4963, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4961, 5000, 4979, 5000, 0, 0, 0⟩
          | 2 => some ⟨4970, 4999, 5000, 4958, 0, 0, 0⟩
          | 3 => some ⟨4994, 4996, 5000, 4972, 4997, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4996, 5000, 4984, 4953, 0, 0, 0⟩
          | 1 => some ⟨4934, 5000, 5000, 4930, 0, 0, 0⟩
          | 2 => some ⟨5000, 4992, 4941, 5000, 0, 0, 0⟩
          | 3 => some ⟨4895, 5000, 4981, 4899, 4875, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4959, 4985, 4985, 4861, 0, 0⟩
          | 1 => some ⟨4996, 5000, 4914, 4914, 4881, 0, 0⟩
          | 2 => some ⟨4847, 5000, 4690, 4724, 4698, 0, 0⟩
          | 3 => some ⟨4847, 5000, 4724, 4690, 4698, 0, 0⟩
          | 4 => some ⟨4886, 5000, 4698, 4698, 4799, 4564, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4998, 4998, 4982, 0, 0, 0⟩
          | 1 => some ⟨4999, 4999, 5000, 5000, 0, 0, 0⟩
          | 2 => some ⟨4999, 5000, 4999, 5000, 0, 0, 0⟩
          | 3 => some ⟨4935, 4838, 4838, 5000, 4894, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4981, 5000, 5000, 4961, 0, 0, 0⟩
          | 1 => some ⟨5000, 4943, 4936, 4891, 0, 0, 0⟩
          | 2 => some ⟨5000, 4953, 5000, 5000, 0, 0, 0⟩
          | 3 => some ⟨4940, 5000, 4992, 4888, 4966, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4943, 4936, 5000, 4891, 0, 0, 0⟩
          | 1 => some ⟨(-5000 : ℤ), (-5000 : ℤ), (-5000 : ℤ), (-4946 : ℤ), 0, 0, 0⟩
          | 2 => some ⟨4999, 5000, 4999, 5000, 0, 0, 0⟩
          | 3 => some ⟨4981, 4999, 5000, 4990, 4974, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4934, 5000, 5000, 4921, 4886, 0, 0⟩
          | 1 => some ⟨5000, 4981, 4999, 4990, 4974, 0, 0⟩
          | 2 => some ⟨5000, 4916, 5000, 4993, 4953, 0, 0⟩
          | 3 => some ⟨4890, 4858, 5000, 5000, 4853, 0, 0⟩
          | 4 => some ⟨5000, 4999, 4964, 4958, 4920, 4812, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4943, 5000, 4936, 4891, 0, 0, 0⟩
          | 1 => some ⟨4999, 4999, 5000, 5000, 0, 0, 0⟩
          | 2 => some ⟨(-5000 : ℤ), (-5000 : ℤ), (-5000 : ℤ), (-4946 : ℤ), 0, 0, 0⟩
          | 3 => some ⟨4981, 5000, 4999, 4990, 4974, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 4981, 5000, 4961, 0, 0, 0⟩
          | 1 => some ⟨4998, 5000, 4998, 4982, 0, 0, 0⟩
          | 2 => some ⟨4936, 4943, 5000, 4891, 0, 0, 0⟩
          | 3 => some ⟨5000, 4934, 5000, 4921, 4886, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4953, 5000, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4999, 4999, 5000, 0, 0, 0⟩
          | 2 => some ⟨5000, 4999, 4999, 5000, 0, 0, 0⟩
          | 3 => some ⟨4916, 5000, 5000, 4993, 4953, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4940, 4992, 4888, 4966, 0, 0⟩
          | 1 => some ⟨4838, 4935, 4838, 5000, 4894, 0, 0⟩
          | 2 => some ⟨4999, 4981, 5000, 4990, 4974, 0, 0⟩
          | 3 => some ⟨4858, 4890, 5000, 5000, 4853, 0, 0⟩
          | 4 => some ⟨4999, 5000, 4964, 4920, 4958, 4812, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4981, 5000, 5000, 4961, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4953, 5000, 0, 0, 0⟩
          | 2 => some ⟨5000, 4936, 4943, 4891, 0, 0, 0⟩
          | 3 => some ⟨4940, 4992, 5000, 4888, 4966, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨(-5000 : ℤ), (-5000 : ℤ), (-5000 : ℤ), (-4982 : ℤ), 0, 0, 0⟩
          | 1 => some ⟨5000, 4981, 5000, 4961, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4981, 4961, 0, 0, 0⟩
          | 3 => some ⟨5000, 5000, 5000, 4977, 4959, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4981, 4961, 0, 0, 0⟩
          | 1 => some ⟨4936, 5000, 4943, 4891, 0, 0, 0⟩
          | 2 => some ⟨4998, 4998, 5000, 4982, 0, 0, 0⟩
          | 3 => some ⟨5000, 5000, 4934, 4921, 4886, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4977, 4959, 0, 0⟩
          | 1 => some ⟨4992, 4940, 5000, 4888, 4966, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4934, 4921, 4886, 0, 0⟩
          | 3 => some ⟨4878, 4878, 5000, 4941, 4852, 0, 0⟩
          | 4 => some ⟨4943, 4943, 5000, 4951, 4951, 4785, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4934, 5000, 5000, 4921, 4886, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4916, 4993, 4953, 0, 0⟩
          | 2 => some ⟨5000, 4999, 4981, 4990, 4974, 0, 0⟩
          | 3 => some ⟨4890, 5000, 4858, 5000, 4853, 0, 0⟩
          | 4 => some ⟨5000, 4964, 4999, 4958, 4920, 4812, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4977, 4959, 0, 0⟩
          | 1 => some ⟨5000, 4934, 5000, 4921, 4886, 0, 0⟩
          | 2 => some ⟨4992, 5000, 4940, 4888, 4966, 0, 0⟩
          | 3 => some ⟨4878, 5000, 4878, 4941, 4852, 0, 0⟩
          | 4 => some ⟨4943, 5000, 4943, 4951, 4951, 4785, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4992, 4940, 4888, 4966, 0, 0⟩
          | 1 => some ⟨4999, 5000, 4981, 4990, 4974, 0, 0⟩
          | 2 => some ⟨4838, 4838, 4935, 5000, 4894, 0, 0⟩
          | 3 => some ⟨4858, 5000, 4890, 5000, 4853, 0, 0⟩
          | 4 => some ⟨4999, 4964, 5000, 4920, 4958, 4812, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4878, 4878, 4941, 4852, 0, 0⟩
          | 1 => some ⟨5000, 4890, 4858, 5000, 4853, 0, 0⟩
          | 2 => some ⟨5000, 4858, 4890, 5000, 4853, 0, 0⟩
          | 3 => some ⟨4884, 4884, 4884, 4953, 5000, 0, 0⟩
          | 4 => some ⟨5000, 4974, 4974, 4949, 4914, 4861, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨5000, 4943, 4943, 4951, 4951, 4785, 0⟩
          | 1 => some ⟨4964, 5000, 4999, 4958, 4920, 4812, 0⟩
          | 2 => some ⟨4964, 4999, 5000, 4920, 4958, 4812, 0⟩
          | 3 => some ⟨4974, 5000, 4974, 4949, 4914, 4861, 0⟩
          | 4 => some ⟨4974, 4974, 5000, 4914, 4949, 4861, 0⟩
          | 5 => some ⟨5000, 5000, 5000, 4931, 4931, 4931, 4722⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private lemma cert_k5p4_m9_yS3 : checkYRowS3 yRow_k5p4_m9 = true := by decide +kernel

private def ws_k5p4_m9 : List ℤ := [10, 8, 3, 12, 1, 1, 4, 1]

private def pack_k5p4_m9 : Pack5 := ⟨
  ⟨⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (4, [0, 0, 1, 0, 0, 0, 0, 1]), (1, [0, 0, 0, 0, 0, 0, 0, -1]), (7, [0, 0, -1, 0, 0, 0, 0, -2])⟩, ⟨(0, []), (3, [0, 0, 1, 0, 0, 0, 0, 0]), (0, []), (0, []), (8, [0, 0, -1, 0, 1, 0, 1, 0])⟩, ⟨(0, []), (0, []), (1, [0, 0, 0, 0, 0, 0, 0, 1]), (0, []), (39, [1, 1, 1, 1, 1, 2, 0, -1])⟩, ⟨(1, [0, 0, 0, 0, 0, 0, 0, 1]), (7, [0, 0, -1, 0, 0, 0, 1, 0]), (5, [0, 0, -1, 0, -1, 0, 0, 1]), (25, [0, 1, 1, -1, 0, -1, 0, 1]), (20, [-1, -1, 0, 0, 0, -1, 0, 1])⟩⟩,
  ⟨⟨(0, []), (0, []), (3, [0, 0, 1, 0, 0, 0, 0, 0]), (0, []), (8, [0, 0, -1, 0, -1, 0, -1, 0])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (2, [0, 0, 0, 0, 1, 0, 0, 1])⟩, ⟨(4, [0, 0, 1, 0, 0, 0, 0, 1]), (0, []), (0, []), (1, [0, 0, 0, 0, 0, 0, 0, 1]), (4, [0, 0, -1, 0, 0, 0, 0, 1])⟩, ⟨(1, [0, 0, 0, 0, 0, 0, 0, -1]), (0, []), (0, []), (0, []), (13, [0, 1, 1, 0, 0, 1, 0, 1])⟩, ⟨(8, [0, 0, -1, 0, -1, 0, 0, -2]), (0, []), (8, [0, 0, -1, 0, 1, 0, -1, 0]), (18, [-1, 0, 1, 0, 0, -2, 0, -1]), (63, [2, -1, 0, 1, 1, 1, 0, 1])⟩⟩,
  ⟨⟨(0, []), (4, [0, 0, 1, 0, 0, 0, 0, 1]), (0, []), (1, [0, 0, 0, 0, 0, 0, 0, -1]), (7, [0, 0, -1, 0, 0, 0, 0, -2])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (7, [0, 0, -1, 0, 0, 0, 0, 2])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (2, [0, 0, 0, 0, -1, 0, 0, 1])⟩, ⟨(0, []), (1, [0, 0, 0, 0, 0, 0, 0, -1]), (0, []), (0, []), (29, [0, 0, 0, -1, 0, 0, -2, 1])⟩, ⟨(7, [0, 0, -1, 0, 0, 0, 0, 2]), (8, [0, 0, -1, 0, -1, 0, 0, -2]), (2, [0, 0, 0, 0, -1, 0, 0, 1]), (30, [0, 0, 0, 1, 1, 0, 2, 1]), (25, [0, 1, 2, 0, 2, 0, 0, -1])⟩⟩,
  ⟨⟨(0, []), (1, [0, 0, 0, 0, 0, 0, 0, 1]), (0, []), (0, []), (39, [1, 1, 1, 1, -1, -2, 0, -1])⟩, ⟨(0, []), (0, []), (1, [0, 0, 0, 0, 0, 0, 0, -1]), (0, []), (29, [0, 0, 0, -1, 0, 0, 2, 1])⟩, ⟨(1, [0, 0, 0, 0, 0, 0, 0, -1]), (0, []), (0, []), (0, []), (35, [1, -1, 1, -1, 0, -1, 0, 1])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (19, [1, 1, 0, 0, 0, 0, 0, 1])⟩, ⟨(18, [0, 0, 0, 0, 1, 0, -2, 1]), (39, [-1, 1, 1, -1, -1, 2, 0, -1]), (61, [0, -1, 1, 2, 0, 1, 0, 1]), (12, [-1, 0, 0, 0, 1, 0, 0, 1]), (45, [0, -2, -2, 0, 0, 0, 0, 1])⟩⟩,
  ⟨⟨(1, [0, 0, 0, 0, 0, 0, 0, 1]), (5, [0, 0, -1, 0, 1, 0, 0, 1]), (7, [0, 0, -1, 0, 0, 0, -1, 0]), (27, [1, 0, 1, -1, 0, 1, 0, 1]), (62, [-2, -1, 0, 1, 0, 1, 0, 1])⟩, ⟨(7, [0, 0, -1, 0, 0, 0, 0, 2]), (2, [0, 0, 0, 0, 1, 0, 0, 1]), (8, [0, 0, -1, 0, 1, 0, 0, -2]), (30, [0, 0, 0, 1, -1, 0, -2, 1]), (27, [1, 0, 2, 0, -2, 0, 0, -1])⟩, ⟨(8, [0, 0, -1, 0, 1, 0, 0, -2]), (8, [0, 0, -1, 0, -1, 0, 1, 0]), (0, []), (16, [0, -1, 1, 0, 0, 2, 0, -1]), (83, [0, 2, 0, 2, -1, -1, 0, 1])⟩, ⟨(18, [0, 0, 0, 0, -1, 0, 2, 1]), (63, [-1, 0, 1, 2, 0, -1, 0, 1]), (17, [0, -1, 1, 0, 1, -2, 0, -1]), (10, [0, -1, 0, 0, -1, 0, 0, 1]), (61, [-2, 1, -2, 0, 0, 0, 0, 1])⟩, ⟨(23, [-1, 0, 2, 0, 0, 0, 0, -1]), (99, [2, -1, 0, -2, 1, -1, 0, 1]), (83, [0, 2, 0, -2, -1, 1, 0, 1]), (61, [2, 1, -2, 0, 0, 0, 0, 1]), (4, [0, 0, 0, 0, 0, 0, 0, -2])⟩⟩
⟩

private lemma cert_k5p4_m9_ws_nonneg : ∀ w ∈ ws_k5p4_m9, (0 : ℤ) ≤ w := by decide +kernel

private lemma cert_k5p4_m9_pack_wf : packWf ws_k5p4_m9 pack_k5p4_m9 = true := by decide +kernel

private def k5p4_m9_ok (p : Pat5) : Bool :=
  if patHasK5MinusP4Bool p then true
  else
    match balAB20Fast 9 yRow_k5p4_m9 p, rain5EvalPack 9 ws_k5p4_m9 pack_k5p4_m9 p with
    | (a20, b20), (s5, d4) =>
      let gv := a20 - s5
      let dv := b20 + d4
      intPos gv && intPos ((6 : ℤ) * gv - dv)

private lemma k5p4_m9_q0_c0 : (((pat5TreeToList orbitsTree7_q0).drop 0).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c1 : (((pat5TreeToList orbitsTree7_q0).drop 32).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c2 : (((pat5TreeToList orbitsTree7_q0).drop 64).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c3 : (((pat5TreeToList orbitsTree7_q0).drop 96).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c4 : (((pat5TreeToList orbitsTree7_q0).drop 128).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c5 : (((pat5TreeToList orbitsTree7_q0).drop 160).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c6 : (((pat5TreeToList orbitsTree7_q0).drop 192).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c7 : (((pat5TreeToList orbitsTree7_q0).drop 224).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c8 : (((pat5TreeToList orbitsTree7_q0).drop 256).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_c9 : (((pat5TreeToList orbitsTree7_q0).drop 288).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q0_len : (pat5TreeToList orbitsTree7_q0).length ≤ 320 := by decide +kernel
private lemma k5p4_m9_q0_ok : orbitsTree7_q0.all k5p4_m9_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q0 k5p4_m9_ok
    k5p4_m9_q0_c0 k5p4_m9_q0_c1 k5p4_m9_q0_c2 k5p4_m9_q0_c3 k5p4_m9_q0_c4 k5p4_m9_q0_c5 k5p4_m9_q0_c6 k5p4_m9_q0_c7 k5p4_m9_q0_c8 k5p4_m9_q0_c9 k5p4_m9_q0_len
private lemma k5p4_m9_q1_c0 : (((pat5TreeToList orbitsTree7_q1).drop 0).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c1 : (((pat5TreeToList orbitsTree7_q1).drop 32).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c2 : (((pat5TreeToList orbitsTree7_q1).drop 64).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c3 : (((pat5TreeToList orbitsTree7_q1).drop 96).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c4 : (((pat5TreeToList orbitsTree7_q1).drop 128).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c5 : (((pat5TreeToList orbitsTree7_q1).drop 160).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c6 : (((pat5TreeToList orbitsTree7_q1).drop 192).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c7 : (((pat5TreeToList orbitsTree7_q1).drop 224).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c8 : (((pat5TreeToList orbitsTree7_q1).drop 256).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_c9 : (((pat5TreeToList orbitsTree7_q1).drop 288).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q1_len : (pat5TreeToList orbitsTree7_q1).length ≤ 320 := by decide +kernel
private lemma k5p4_m9_q1_ok : orbitsTree7_q1.all k5p4_m9_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q1 k5p4_m9_ok
    k5p4_m9_q1_c0 k5p4_m9_q1_c1 k5p4_m9_q1_c2 k5p4_m9_q1_c3 k5p4_m9_q1_c4 k5p4_m9_q1_c5 k5p4_m9_q1_c6 k5p4_m9_q1_c7 k5p4_m9_q1_c8 k5p4_m9_q1_c9 k5p4_m9_q1_len
private lemma k5p4_m9_q2_c0 : (((pat5TreeToList orbitsTree7_q2).drop 0).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c1 : (((pat5TreeToList orbitsTree7_q2).drop 32).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c2 : (((pat5TreeToList orbitsTree7_q2).drop 64).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c3 : (((pat5TreeToList orbitsTree7_q2).drop 96).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c4 : (((pat5TreeToList orbitsTree7_q2).drop 128).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c5 : (((pat5TreeToList orbitsTree7_q2).drop 160).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c6 : (((pat5TreeToList orbitsTree7_q2).drop 192).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c7 : (((pat5TreeToList orbitsTree7_q2).drop 224).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c8 : (((pat5TreeToList orbitsTree7_q2).drop 256).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_c9 : (((pat5TreeToList orbitsTree7_q2).drop 288).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q2_len : (pat5TreeToList orbitsTree7_q2).length ≤ 320 := by decide +kernel
private lemma k5p4_m9_q2_ok : orbitsTree7_q2.all k5p4_m9_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q2 k5p4_m9_ok
    k5p4_m9_q2_c0 k5p4_m9_q2_c1 k5p4_m9_q2_c2 k5p4_m9_q2_c3 k5p4_m9_q2_c4 k5p4_m9_q2_c5 k5p4_m9_q2_c6 k5p4_m9_q2_c7 k5p4_m9_q2_c8 k5p4_m9_q2_c9 k5p4_m9_q2_len
private lemma k5p4_m9_q3_c0 : (((pat5TreeToList orbitsTree7_q3).drop 0).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c1 : (((pat5TreeToList orbitsTree7_q3).drop 32).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c2 : (((pat5TreeToList orbitsTree7_q3).drop 64).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c3 : (((pat5TreeToList orbitsTree7_q3).drop 96).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c4 : (((pat5TreeToList orbitsTree7_q3).drop 128).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c5 : (((pat5TreeToList orbitsTree7_q3).drop 160).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c6 : (((pat5TreeToList orbitsTree7_q3).drop 192).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c7 : (((pat5TreeToList orbitsTree7_q3).drop 224).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c8 : (((pat5TreeToList orbitsTree7_q3).drop 256).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_c9 : (((pat5TreeToList orbitsTree7_q3).drop 288).take 32).all k5p4_m9_ok = true := by decide +kernel
private lemma k5p4_m9_q3_len : (pat5TreeToList orbitsTree7_q3).length ≤ 320 := by decide +kernel
private lemma k5p4_m9_q3_ok : orbitsTree7_q3.all k5p4_m9_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q3 k5p4_m9_ok
    k5p4_m9_q3_c0 k5p4_m9_q3_c1 k5p4_m9_q3_c2 k5p4_m9_q3_c3 k5p4_m9_q3_c4 k5p4_m9_q3_c5 k5p4_m9_q3_c6 k5p4_m9_q3_c7 k5p4_m9_q3_c8 k5p4_m9_q3_c9 k5p4_m9_q3_len
private lemma k5p4_m9_roots_ok : k5p4_m9_ok orbitsTree7_r = true ∧ k5p4_m9_ok orbitsTree7_rL = true ∧ k5p4_m9_ok orbitsTree7_rR = true := by decide +kernel
private lemma k5p4_m9_tree_ok : orbitsTree7.all k5p4_m9_ok = true := by
  unfold orbitsTree7 orbitsTree7_L orbitsTree7_R
  exact Pat5Tree.all_of_split k5p4_m9_roots_ok.1
    (Pat5Tree.all_of_split k5p4_m9_roots_ok.2.1 k5p4_m9_q0_ok k5p4_m9_q1_ok)
    (Pat5Tree.all_of_split k5p4_m9_roots_ok.2.2 k5p4_m9_q2_ok k5p4_m9_q3_ok)

/-- Pure-kernel proof: every balanced `9`-coloring of `K_{9t+1}` (`t ≥ 1`) contains a rainbow `K_5 - (P_3 ⊔ K_2)`. -/
theorem hasRainbow_K5MinusP4_m9 {n t : ℕ} (c : BalancedColoring n 9 t)
    (hn : n = 9 * t + 1) (ht : 1 ≤ t) : HasRainbow c graphK5MinusP4 :=
  hasRainbow_K5MinusP4_of_rain5_cert c hn (by decide) ht (by decide) yRow_k5p4_m9 cert_k5p4_m9_yS3
    ws_k5p4_m9 pack_k5p4_m9 cert_k5p4_m9_ws_nonneg cert_k5p4_m9_pack_wf k5p4_m9_tree_ok

end Erdos811.K5MinusP4Ge8
