import Erdos811.K5MinusP4Ge8Core

/-! # `K_5 - (P_3 ⊔ K_2)` Pure-Kernel Certificate (m = 10, t₀ = 1, 9 five-value cuts) -/

namespace Erdos811.K5MinusP4Ge8

open Finset
open scoped BigOperators
open Erdos811
open Erdos811.K4Ge9

private def yRow_k5p4_m10 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨(-3918 : ℤ), (-5000 : ℤ), 0, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4998, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4998, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4993, 4988, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 4956, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4998, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4993, 4988, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 4956, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 4993, 4988, 0, 0, 0, 0⟩
          | 1 => some ⟨4971, 5000, 4930, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4987, 4959, 4999, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4956, 0, 0, 0⟩
          | 1 => some ⟨5000, 4987, 4959, 4999, 0, 0, 0⟩
          | 2 => some ⟨5000, 4959, 4987, 4999, 0, 0, 0⟩
          | 3 => some ⟨5000, 4921, 4921, 4921, 4898, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4992, 4995, 0, 0, 0, 0⟩
          | 1 => some ⟨4997, 4971, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨4993, 4973, 4984, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4997, 4971, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4962, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4981, 5000, 4995, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4993, 4973, 4984, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4981, 5000, 4995, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4829, 4763, 0, 0, 0⟩
          | 3 => some ⟨5000, 5000, 4963, 4963, 4952, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4948, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4971, 0, 0, 0, 0⟩
          | 2 => some ⟨4996, 4990, 5000, 4950, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4971, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4986, 0, 0, 0, 0⟩
          | 2 => some ⟨4989, 5000, 4995, 4985, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4996, 4990, 5000, 4950, 0, 0, 0⟩
          | 1 => some ⟨4989, 5000, 4995, 4985, 0, 0, 0⟩
          | 2 => some ⟨4997, 4968, 5000, 4975, 0, 0, 0⟩
          | 3 => some ⟨5000, 5000, 4978, 4978, 4959, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4997, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4994, 4984, 0, 0, 0⟩
          | 2 => some ⟨5000, 4964, 4977, 4980, 0, 0, 0⟩
          | 3 => some ⟨4988, 4993, 4986, 5000, 4996, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4994, 4984, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4987, 4979, 0, 0, 0⟩
          | 2 => some ⟨5000, 4990, 5000, 4987, 0, 0, 0⟩
          | 3 => some ⟨4995, 4969, 4981, 5000, 4964, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4964, 4977, 4980, 0, 0, 0⟩
          | 1 => some ⟨5000, 4990, 5000, 4987, 0, 0, 0⟩
          | 2 => some ⟨4989, 5000, 4998, 4934, 0, 0, 0⟩
          | 3 => some ⟨5000, 4986, 4951, 4951, 4933, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4988, 4993, 4986, 5000, 4996, 0, 0⟩
          | 1 => some ⟨4995, 4969, 4981, 5000, 4964, 0, 0⟩
          | 2 => some ⟨5000, 4986, 4951, 4951, 4933, 0, 0⟩
          | 3 => some ⟨5000, 4964, 4956, 4979, 4960, 0, 0⟩
          | 4 => some ⟨5000, 4926, 4900, 4871, 4871, 4832, 0⟩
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
          | 0 => some ⟨5000, 4992, 4995, 0, 0, 0, 0⟩
          | 1 => some ⟨4997, 4971, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨4993, 4973, 4984, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4948, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4971, 0, 0, 0, 0⟩
          | 2 => some ⟨4996, 4990, 5000, 4950, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4997, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4994, 4984, 0, 0, 0⟩
          | 2 => some ⟨5000, 4964, 4977, 4980, 0, 0, 0⟩
          | 3 => some ⟨4988, 4993, 4986, 5000, 4996, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4997, 4971, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4962, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4981, 5000, 4995, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4971, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4986, 0, 0, 0, 0⟩
          | 2 => some ⟨4989, 5000, 4995, 4985, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4994, 4984, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4987, 4979, 0, 0, 0⟩
          | 2 => some ⟨5000, 4990, 5000, 4987, 0, 0, 0⟩
          | 3 => some ⟨4995, 4969, 4981, 5000, 4964, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4993, 4973, 4984, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4981, 5000, 4995, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4829, 4763, 0, 0, 0⟩
          | 3 => some ⟨5000, 5000, 4963, 4963, 4952, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4996, 4990, 5000, 4950, 0, 0, 0⟩
          | 1 => some ⟨4989, 5000, 4995, 4985, 0, 0, 0⟩
          | 2 => some ⟨4997, 4968, 5000, 4975, 0, 0, 0⟩
          | 3 => some ⟨5000, 5000, 4978, 4978, 4959, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4964, 4977, 4980, 0, 0, 0⟩
          | 1 => some ⟨5000, 4990, 5000, 4987, 0, 0, 0⟩
          | 2 => some ⟨4989, 5000, 4998, 4934, 0, 0, 0⟩
          | 3 => some ⟨5000, 4986, 4951, 4951, 4933, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4988, 4993, 5000, 4986, 4996, 0, 0⟩
          | 1 => some ⟨4995, 4969, 5000, 4981, 4964, 0, 0⟩
          | 2 => some ⟨5000, 4964, 4979, 4956, 4960, 0, 0⟩
          | 3 => some ⟨5000, 4986, 4951, 4951, 4933, 0, 0⟩
          | 4 => some ⟨5000, 4926, 4871, 4900, 4871, 4832, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4986, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4962, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4987, 4979, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4971, 0, 0, 0, 0⟩
          | 1 => some ⟨4971, 4997, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4994, 4984, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4989, 4995, 4985, 0, 0, 0⟩
          | 1 => some ⟨4981, 5000, 5000, 4995, 0, 0, 0⟩
          | 2 => some ⟨4990, 5000, 5000, 4987, 0, 0, 0⟩
          | 3 => some ⟨4969, 4995, 5000, 4981, 4964, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4971, 0, 0, 0, 0⟩
          | 1 => some ⟨4971, 4997, 5000, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4994, 4984, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4948, 0, 0, 0, 0⟩
          | 1 => some ⟨4992, 5000, 4995, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 4997, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4990, 4996, 5000, 4950, 0, 0, 0⟩
          | 1 => some ⟨4973, 4993, 4984, 5000, 0, 0, 0⟩
          | 2 => some ⟨4964, 5000, 4977, 4980, 0, 0, 0⟩
          | 3 => some ⟨4993, 4988, 5000, 4986, 4996, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4989, 4995, 4985, 0, 0, 0⟩
          | 1 => some ⟨4981, 5000, 5000, 4995, 0, 0, 0⟩
          | 2 => some ⟨4990, 5000, 5000, 4987, 0, 0, 0⟩
          | 3 => some ⟨4969, 4995, 5000, 4981, 4964, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4990, 4996, 5000, 4950, 0, 0, 0⟩
          | 1 => some ⟨4973, 4993, 4984, 5000, 0, 0, 0⟩
          | 2 => some ⟨4964, 5000, 4977, 4980, 0, 0, 0⟩
          | 3 => some ⟨4993, 4988, 5000, 4986, 4996, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4968, 4997, 5000, 4975, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4829, 4763, 0, 0, 0⟩
          | 2 => some ⟨5000, 4989, 4998, 4934, 0, 0, 0⟩
          | 3 => some ⟨4964, 5000, 4979, 4956, 4960, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4978, 4978, 4959, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4963, 4963, 4952, 0, 0⟩
          | 2 => some ⟨4986, 5000, 4951, 4951, 4933, 0, 0⟩
          | 3 => some ⟨4986, 5000, 4951, 4951, 4933, 0, 0⟩
          | 4 => some ⟨4926, 5000, 4871, 4871, 4900, 4832, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4949, 4949, 4955, 0, 0, 0⟩
          | 1 => some ⟨4980, 5000, 4989, 4974, 0, 0, 0⟩
          | 2 => some ⟨4980, 4989, 5000, 4974, 0, 0, 0⟩
          | 3 => some ⟨5000, 4974, 4974, 4984, 4989, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4970, 5000, 4987, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 5000, 4994, 0, 0, 0⟩
          | 2 => some ⟨5000, 4989, 5000, 5000, 0, 0, 0⟩
          | 3 => some ⟨4999, 4991, 5000, 4972, 4991, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4994, 0, 0, 0⟩
          | 1 => some ⟨(-5000 : ℤ), (-5000 : ℤ), (-5000 : ℤ), (-4985 : ℤ), 0, 0, 0⟩
          | 2 => some ⟨5000, 4989, 4980, 4974, 0, 0, 0⟩
          | 3 => some ⟨4983, 4999, 5000, 4985, 4975, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4982, 5000, 4974, 4956, 0, 0⟩
          | 1 => some ⟨5000, 4983, 4999, 4985, 4975, 0, 0⟩
          | 2 => some ⟨5000, 4980, 5000, 5000, 4974, 0, 0⟩
          | 3 => some ⟨4931, 4938, 4988, 5000, 4940, 0, 0⟩
          | 4 => some ⟨5000, 4978, 4984, 4972, 4955, 4923, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4994, 0, 0, 0⟩
          | 1 => some ⟨5000, 4980, 4989, 4974, 0, 0, 0⟩
          | 2 => some ⟨(-5000 : ℤ), (-5000 : ℤ), (-5000 : ℤ), (-4985 : ℤ), 0, 0, 0⟩
          | 3 => some ⟨4983, 5000, 4999, 4985, 4975, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 4970, 4987, 5000, 0, 0, 0⟩
          | 1 => some ⟨4949, 5000, 4949, 4955, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 4994, 0, 0, 0⟩
          | 3 => some ⟨4982, 5000, 5000, 4974, 4956, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4989, 5000, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4989, 4980, 5000, 4974, 0, 0, 0⟩
          | 2 => some ⟨4989, 5000, 4980, 4974, 0, 0, 0⟩
          | 3 => some ⟨4980, 5000, 5000, 5000, 4974, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4991, 4999, 5000, 4972, 4991, 0, 0⟩
          | 1 => some ⟨4974, 5000, 4974, 4984, 4989, 0, 0⟩
          | 2 => some ⟨4999, 4983, 5000, 4985, 4975, 0, 0⟩
          | 3 => some ⟨4938, 4931, 4988, 5000, 4940, 0, 0⟩
          | 4 => some ⟨4978, 5000, 4984, 4955, 4972, 4923, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4970, 4987, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4989, 5000, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 4994, 0, 0, 0⟩
          | 3 => some ⟨4999, 5000, 4991, 4972, 4991, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨(-4866 : ℤ), (-4866 : ℤ), (-4866 : ℤ), (-5000 : ℤ), 0, 0, 0⟩
          | 1 => some ⟨4987, 4970, 5000, 5000, 0, 0, 0⟩
          | 2 => some ⟨4987, 5000, 4970, 5000, 0, 0, 0⟩
          | 3 => some ⟨5000, 4980, 4980, 4985, 4974, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4987, 4970, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 5000, 4994, 0, 0, 0⟩
          | 2 => some ⟨4949, 4949, 5000, 4955, 0, 0, 0⟩
          | 3 => some ⟨4982, 5000, 5000, 4974, 4956, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4980, 5000, 4980, 4985, 4974, 0, 0⟩
          | 1 => some ⟨5000, 4999, 4991, 4972, 4991, 0, 0⟩
          | 2 => some ⟨5000, 4982, 5000, 4974, 4956, 0, 0⟩
          | 3 => some ⟨4998, 4998, 5000, 4994, 4989, 0, 0⟩
          | 4 => some ⟨5000, 5000, 5000, 4990, 4990, 4948, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4982, 4974, 4956, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4980, 5000, 4974, 0, 0⟩
          | 2 => some ⟨5000, 4999, 4983, 4985, 4975, 0, 0⟩
          | 3 => some ⟨4931, 4988, 4938, 5000, 4940, 0, 0⟩
          | 4 => some ⟨5000, 4984, 4978, 4972, 4955, 4923, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4980, 4980, 5000, 4985, 4974, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4982, 4974, 4956, 0, 0⟩
          | 2 => some ⟨5000, 4991, 4999, 4972, 4991, 0, 0⟩
          | 3 => some ⟨4998, 5000, 4998, 4994, 4989, 0, 0⟩
          | 4 => some ⟨5000, 5000, 5000, 4990, 4990, 4948, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4991, 5000, 4999, 4972, 4991, 0, 0⟩
          | 1 => some ⟨4999, 5000, 4983, 4985, 4975, 0, 0⟩
          | 2 => some ⟨4974, 4974, 5000, 4984, 4989, 0, 0⟩
          | 3 => some ⟨4938, 4988, 4931, 5000, 4940, 0, 0⟩
          | 4 => some ⟨4978, 4984, 5000, 4955, 4972, 4923, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4998, 4998, 4994, 4989, 0, 0⟩
          | 1 => some ⟨4988, 4931, 4938, 5000, 4940, 0, 0⟩
          | 2 => some ⟨4988, 4938, 4931, 5000, 4940, 0, 0⟩
          | 3 => some ⟨4946, 4946, 4946, 4998, 5000, 0, 0⟩
          | 4 => some ⟨4996, 4982, 4982, 5000, 4955, 4939, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4990, 4990, 4948, 0⟩
          | 1 => some ⟨4984, 5000, 4978, 4972, 4955, 4923, 0⟩
          | 2 => some ⟨4984, 4978, 5000, 4955, 4972, 4923, 0⟩
          | 3 => some ⟨4982, 4996, 4982, 5000, 4955, 4939, 0⟩
          | 4 => some ⟨4982, 4982, 4996, 4955, 5000, 4939, 0⟩
          | 5 => some ⟨5000, 5000, 5000, 4968, 4968, 4968, 4852⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private lemma cert_k5p4_m10_yS3 : checkYRowS3 yRow_k5p4_m10 = true := by decide +kernel

private def ws_k5p4_m10 : List ℤ := [11, 1, 1, 2, 1, 1, 3, 3, 2]

private def pack_k5p4_m10 : Pack5 := ⟨
  ⟨⟨(2, [0, 0, 1, 0, 1, 0, 0, 0, 0]), (4, [0, 0, 0, 0, 0, 2, 0, 0, 0]), (4, [0, 0, 0, 0, 0, -2, 0, 0, 0]), (10, [0, 0, 2, 1, 2, 0, 0, 0, 0]), (0, [])⟩, ⟨(3, [0, 0, 1, 0, -1, 1, 0, 0, 0]), (4, [0, 0, 0, 0, 0, -2, 0, 0, 0]), (3, [0, 1, -1, 0, 0, 1, 0, 0, 0]), (15, [0, 1, -1, 0, -1, 0, 2, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0])⟩, ⟨(5, [0, 0, 0, 0, 2, 1, 0, 0, 0]), (0, []), (2, [0, 0, 0, 0, -1, -1, 0, 0, 0]), (28, [0, 0, 2, -2, 0, -2, -2, 0, 0]), (1, [0, -1, 0, 0, 0, 0, 0, 0, 0])⟩, ⟨(6, [0, 0, -1, -1, 0, 0, 1, 0, 0]), (29, [0, 0, 2, -2, -2, 1, -2, 0, 0]), (6, [0, 0, -2, 1, 0, 0, 0, 0, 0]), (13, [0, 0, 1, 2, 0, 1, 1, 0, 0]), (26, [1, -1, 0, 0, 0, 0, 0, 2, 1])⟩, ⟨(1, [0, 1, 0, 0, 0, 0, 0, 0, 0]), (3, [0, -1, 0, 0, 0, 0, 0, 0, -1]), (2, [0, 1, 0, 0, 0, 1, 0, 0, 0]), (6, [0, -1, 0, 0, 0, 0, 0, -1, -1]), (8, [0, 0, 0, 0, 0, 0, 0, 0, 2])⟩⟩,
  ⟨⟨(5, [0, 0, 0, 0, 2, -1, 0, 0, 0]), (2, [0, 0, 0, 0, -1, 1, 0, 0, 0]), (0, []), (28, [0, 0, 2, -2, 0, 2, 2, 0, 0]), (3, [0, 1, 0, 0, 0, 0, 0, 0, -1])⟩, ⟨(2, [0, 0, 1, 0, 0, 1, 0, 0, 0]), (3, [0, -1, 1, 0, 0, -1, 0, 0, 0]), (5, [0, 0, 0, 0, -2, -1, 0, 0, 0]), (6, [0, 0, -1, -1, 0, 0, -1, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, -1])⟩, ⟨(2, [0, 0, -1, 0, -1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, 1, 0, 0, 0, 0]), (6, [0, 0, -2, 1, 0, 0, 0, 0, 0]), (3, [0, 0, 0, 0, -1, 0, 0, 0, 1])⟩, ⟨(15, [0, 1, -1, 0, 0, 1, -2, 0, 0]), (11, [0, 0, 2, 1, -1, -2, 0, 0, 0]), (29, [0, 0, 2, -2, 2, -1, 2, 0, 0]), (14, [0, 0, 1, 2, -1, 1, -1, 0, 0]), (5, [0, 0, 0, 0, 0, 0, 0, 1, -1])⟩, ⟨(1, [0, 1, 0, 0, 0, 0, 0, 0, 0]), (0, []), (6, [0, -2, 0, 0, 0, 0, 0, 0, 1]), (25, [-1, 0, 0, 0, 0, 0, 0, -2, -1]), (13, [1, 0, 0, 0, 0, 0, 0, 0, 1])⟩⟩,
  ⟨⟨(3, [0, 0, 1, 0, -1, -1, 0, 0, 0]), (3, [0, -1, -1, 0, 0, -1, 0, 0, 0]), (4, [0, 0, 0, 0, 0, 2, 0, 0, 0]), (15, [0, -1, -1, 0, -1, 0, -2, 0, 0]), (3, [0, -1, 0, 0, 0, 0, 0, 0, -1])⟩, ⟨(3, [0, 0, 1, 1, 0, 0, 0, 0, 0]), (2, [0, 0, 1, 0, 1, 0, 0, 0, 0]), (2, [0, 0, 1, 0, 1, 0, 0, 0, 0]), (2, [0, 0, 1, 0, 1, 0, 0, 0, 0]), (1, [0, 0, 0, 0, -1, 0, 0, 0, 0])⟩, ⟨(2, [0, 0, 1, 0, 0, -1, 0, 0, 0]), (5, [0, 0, 0, 0, -2, 1, 0, 0, 0]), (3, [0, 1, 1, 0, 0, 1, 0, 0, 0]), (6, [0, 0, -1, -1, 0, 0, 1, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, -1])⟩, ⟨(3, [0, 0, 1, 0, -1, -1, 0, 0, 0]), (14, [0, 0, -1, 0, 1, 0, 2, 0, 0]), (6, [0, 0, -1, -1, 0, 0, -1, 0, 0]), (2, [0, -1, 0, 0, 0, -1, 0, 0, 0]), (4, [0, 0, 0, 0, 1, 0, -1, 0, 0])⟩, ⟨(0, []), (0, []), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0]), (6, [0, 1, 0, 0, -1, -1, 1, 0, 0]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 1])⟩⟩,
  ⟨⟨(6, [0, 0, -1, -1, 0, 0, -1, 0, 0]), (6, [0, 0, -2, 1, 0, 0, 0, 0, 0]), (29, [0, 0, 2, -2, -2, -1, 2, 0, 0]), (13, [0, 0, 1, 2, 0, -1, -1, 0, 0]), (15, [0, 1, 0, 0, 0, 0, 0, -2, 1])⟩, ⟨(3, [0, 0, 1, 0, -1, 1, 0, 0, 0]), (6, [0, 0, -1, -1, 0, 0, 1, 0, 0]), (14, [0, 0, -1, 0, 1, 0, -2, 0, 0]), (2, [0, 1, 0, 0, 0, 1, 0, 0, 0]), (4, [0, 0, 0, 0, 1, 0, 1, 0, 0])⟩, ⟨(15, [0, -1, -1, 0, 0, -1, 2, 0, 0]), (29, [0, 0, 2, -2, 2, 1, -2, 0, 0]), (11, [0, 0, 2, 1, -1, 2, 0, 0, 0]), (14, [0, 0, 1, 2, -1, -1, 1, 0, 0]), (3, [0, 0, 0, 0, 0, 0, 0, -1, 0])⟩, ⟨(1, [0, 0, 0, 0, -1, 0, 0, 0, 0]), (13, [0, 0, 1, 2, 1, 0, 1, 0, 0]), (13, [0, 0, 1, 2, 1, 0, -1, 0, 0]), (4, [0, 0, -2, 0, 0, 0, 0, 0, 0]), (10, [0, 0, 0, -1, 0, 0, 0, 0, -2])⟩, ⟨(4, [0, 0, 0, 0, 0, -1, -1, 0, 0]), (24, [-1, 1, 0, 0, 0, 0, 0, 2, 0]), (6, [0, -1, 0, 0, 0, 0, 0, 1, 1]), (2, [0, 0, 0, -1, 0, 0, 0, 0, 0]), (13, [1, 0, 0, 0, 0, 0, 0, 0, -1])⟩⟩,
  ⟨⟨(1, [0, -1, 0, 0, 0, 0, 0, 0, 0]), (2, [0, -1, 0, 0, 0, -1, 0, 0, 0]), (1, [0, 1, 0, 0, 0, 0, 0, 0, 0]), (6, [0, 1, 0, 0, 0, 0, 0, 1, -1]), (2, [0, 0, 0, 0, 0, 0, 0, 0, 1])⟩, ⟨(0, []), (1, [0, -1, 0, 0, 0, 0, 0, 0, 0]), (0, []), (6, [0, -1, 0, 0, -1, 1, -1, 0, 0]), (11, [1, 0, 0, 0, 0, 0, 0, 0, 0])⟩, ⟨(1, [0, -1, 0, 0, 0, 0, 0, 0, 0]), (6, [0, 2, 0, 0, 0, 0, 0, 0, 1]), (0, []), (14, [0, 0, 0, 0, 0, 0, 0, 2, -1]), (11, [-1, 0, 0, 0, 0, 0, 0, 0, 0])⟩, ⟨(4, [0, 0, 0, 0, 0, 1, 1, 0, 0]), (6, [0, 1, 0, 0, 0, 0, 0, -1, 1]), (24, [1, -1, 0, 0, 0, 0, 0, -2, 0]), (4, [0, 0, 0, -1, 0, 0, 0, 0, 1]), (44, [-2, 0, 0, 0, 0, 0, 0, 0, 0])⟩, ⟨(2, [0, 0, 0, 0, 0, 0, 0, 0, -1]), (13, [1, 0, 0, 0, 0, 0, 0, 0, -1]), (19, [-1, 0, 0, 0, 0, 0, 0, 0, -2]), (13, [1, 0, 0, 0, 0, 0, 0, 0, 1]), (0, [])⟩⟩
⟩

private lemma cert_k5p4_m10_ws_nonneg : ∀ w ∈ ws_k5p4_m10, (0 : ℤ) ≤ w := by decide +kernel

private lemma cert_k5p4_m10_pack_wf : packWf ws_k5p4_m10 pack_k5p4_m10 = true := by decide +kernel

private def k5p4_m10_ok (p : Pat5) : Bool :=
  if patHasK5MinusP4Bool p then true
  else
    match balAB20Fast 10 yRow_k5p4_m10 p, rain5EvalPack 10 ws_k5p4_m10 pack_k5p4_m10 p with
    | (a20, b20), (s5, d4) =>
      let gv := a20 - s5
      let dv := b20 + d4
      intPos gv && intPos ((7 : ℤ) * gv - dv)

private lemma k5p4_m10_q0_c0 : (((pat5TreeToList orbitsTree7_q0).drop 0).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c1 : (((pat5TreeToList orbitsTree7_q0).drop 32).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c2 : (((pat5TreeToList orbitsTree7_q0).drop 64).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c3 : (((pat5TreeToList orbitsTree7_q0).drop 96).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c4 : (((pat5TreeToList orbitsTree7_q0).drop 128).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c5 : (((pat5TreeToList orbitsTree7_q0).drop 160).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c6 : (((pat5TreeToList orbitsTree7_q0).drop 192).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c7 : (((pat5TreeToList orbitsTree7_q0).drop 224).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c8 : (((pat5TreeToList orbitsTree7_q0).drop 256).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_c9 : (((pat5TreeToList orbitsTree7_q0).drop 288).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q0_len : (pat5TreeToList orbitsTree7_q0).length ≤ 320 := by decide +kernel
private lemma k5p4_m10_q0_ok : orbitsTree7_q0.all k5p4_m10_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q0 k5p4_m10_ok
    k5p4_m10_q0_c0 k5p4_m10_q0_c1 k5p4_m10_q0_c2 k5p4_m10_q0_c3 k5p4_m10_q0_c4 k5p4_m10_q0_c5 k5p4_m10_q0_c6 k5p4_m10_q0_c7 k5p4_m10_q0_c8 k5p4_m10_q0_c9 k5p4_m10_q0_len
private lemma k5p4_m10_q1_c0 : (((pat5TreeToList orbitsTree7_q1).drop 0).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c1 : (((pat5TreeToList orbitsTree7_q1).drop 32).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c2 : (((pat5TreeToList orbitsTree7_q1).drop 64).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c3 : (((pat5TreeToList orbitsTree7_q1).drop 96).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c4 : (((pat5TreeToList orbitsTree7_q1).drop 128).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c5 : (((pat5TreeToList orbitsTree7_q1).drop 160).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c6 : (((pat5TreeToList orbitsTree7_q1).drop 192).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c7 : (((pat5TreeToList orbitsTree7_q1).drop 224).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c8 : (((pat5TreeToList orbitsTree7_q1).drop 256).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_c9 : (((pat5TreeToList orbitsTree7_q1).drop 288).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q1_len : (pat5TreeToList orbitsTree7_q1).length ≤ 320 := by decide +kernel
private lemma k5p4_m10_q1_ok : orbitsTree7_q1.all k5p4_m10_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q1 k5p4_m10_ok
    k5p4_m10_q1_c0 k5p4_m10_q1_c1 k5p4_m10_q1_c2 k5p4_m10_q1_c3 k5p4_m10_q1_c4 k5p4_m10_q1_c5 k5p4_m10_q1_c6 k5p4_m10_q1_c7 k5p4_m10_q1_c8 k5p4_m10_q1_c9 k5p4_m10_q1_len
private lemma k5p4_m10_q2_c0 : (((pat5TreeToList orbitsTree7_q2).drop 0).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c1 : (((pat5TreeToList orbitsTree7_q2).drop 32).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c2 : (((pat5TreeToList orbitsTree7_q2).drop 64).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c3 : (((pat5TreeToList orbitsTree7_q2).drop 96).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c4 : (((pat5TreeToList orbitsTree7_q2).drop 128).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c5 : (((pat5TreeToList orbitsTree7_q2).drop 160).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c6 : (((pat5TreeToList orbitsTree7_q2).drop 192).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c7 : (((pat5TreeToList orbitsTree7_q2).drop 224).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c8 : (((pat5TreeToList orbitsTree7_q2).drop 256).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_c9 : (((pat5TreeToList orbitsTree7_q2).drop 288).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q2_len : (pat5TreeToList orbitsTree7_q2).length ≤ 320 := by decide +kernel
private lemma k5p4_m10_q2_ok : orbitsTree7_q2.all k5p4_m10_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q2 k5p4_m10_ok
    k5p4_m10_q2_c0 k5p4_m10_q2_c1 k5p4_m10_q2_c2 k5p4_m10_q2_c3 k5p4_m10_q2_c4 k5p4_m10_q2_c5 k5p4_m10_q2_c6 k5p4_m10_q2_c7 k5p4_m10_q2_c8 k5p4_m10_q2_c9 k5p4_m10_q2_len
private lemma k5p4_m10_q3_c0 : (((pat5TreeToList orbitsTree7_q3).drop 0).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c1 : (((pat5TreeToList orbitsTree7_q3).drop 32).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c2 : (((pat5TreeToList orbitsTree7_q3).drop 64).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c3 : (((pat5TreeToList orbitsTree7_q3).drop 96).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c4 : (((pat5TreeToList orbitsTree7_q3).drop 128).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c5 : (((pat5TreeToList orbitsTree7_q3).drop 160).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c6 : (((pat5TreeToList orbitsTree7_q3).drop 192).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c7 : (((pat5TreeToList orbitsTree7_q3).drop 224).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c8 : (((pat5TreeToList orbitsTree7_q3).drop 256).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_c9 : (((pat5TreeToList orbitsTree7_q3).drop 288).take 32).all k5p4_m10_ok = true := by decide +kernel
private lemma k5p4_m10_q3_len : (pat5TreeToList orbitsTree7_q3).length ≤ 320 := by decide +kernel
private lemma k5p4_m10_q3_ok : orbitsTree7_q3.all k5p4_m10_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q3 k5p4_m10_ok
    k5p4_m10_q3_c0 k5p4_m10_q3_c1 k5p4_m10_q3_c2 k5p4_m10_q3_c3 k5p4_m10_q3_c4 k5p4_m10_q3_c5 k5p4_m10_q3_c6 k5p4_m10_q3_c7 k5p4_m10_q3_c8 k5p4_m10_q3_c9 k5p4_m10_q3_len
private lemma k5p4_m10_roots_ok : k5p4_m10_ok orbitsTree7_r = true ∧ k5p4_m10_ok orbitsTree7_rL = true ∧ k5p4_m10_ok orbitsTree7_rR = true := by decide +kernel
private lemma k5p4_m10_tree_ok : orbitsTree7.all k5p4_m10_ok = true := by
  unfold orbitsTree7 orbitsTree7_L orbitsTree7_R
  exact Pat5Tree.all_of_split k5p4_m10_roots_ok.1
    (Pat5Tree.all_of_split k5p4_m10_roots_ok.2.1 k5p4_m10_q0_ok k5p4_m10_q1_ok)
    (Pat5Tree.all_of_split k5p4_m10_roots_ok.2.2 k5p4_m10_q2_ok k5p4_m10_q3_ok)

/-- Pure-kernel proof: every balanced `10`-coloring of `K_{10t+1}` (`t ≥ 1`) contains a rainbow `K_5 - (P_3 ⊔ K_2)`. -/
theorem hasRainbow_K5MinusP4_m10 {n t : ℕ} (c : BalancedColoring n 10 t)
    (hn : n = 10 * t + 1) (ht : 1 ≤ t) : HasRainbow c graphK5MinusP4 :=
  hasRainbow_K5MinusP4_of_rain5_cert c hn (by decide) ht (by decide) yRow_k5p4_m10 cert_k5p4_m10_yS3
    ws_k5p4_m10 pack_k5p4_m10 cert_k5p4_m10_ws_nonneg cert_k5p4_m10_pack_wf k5p4_m10_tree_ok

end Erdos811.K5MinusP4Ge8
