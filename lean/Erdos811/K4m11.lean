import Erdos811.K4Ge9Core

/-! # `K_4` Pure-Kernel Certificate (m = 11, t₀ = 1) -/

namespace Erdos811.K4Ge9

open Finset
open scoped BigOperators
open Erdos811

private def yRow_k4_m11 (r1 r2 r3 r4 r5 : ℕ) : Option (Vec7 ℤ) :=
  match r1 with
  | 0 =>
    match r2 with
    | 0 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, (-5000 : ℤ), 0, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4983, 5000, 0, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 4983, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4956, 4979, 0, 0, 0, 0⟩
          | 2 => some ⟨4999, 5000, 5000, 4962, 0, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4983, 5000, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4956, 4979, 0, 0, 0, 0⟩
          | 2 => some ⟨4999, 5000, 5000, 4962, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 4956, 4979, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4791, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4928, 4939, 5000, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4999, 5000, 5000, 4962, 0, 0, 0⟩
          | 1 => some ⟨5000, 4928, 4939, 5000, 0, 0, 0⟩
          | 2 => some ⟨5000, 4939, 4928, 5000, 0, 0, 0⟩
          | 3 => some ⟨5000, 4881, 4881, 4881, 4857, 0, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4995, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4994, 0, 0, 0, 0⟩
          | 2 => some ⟨4989, 4986, 5000, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4994, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4743, 4723, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4983, 5000, 4957, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4989, 4986, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4983, 5000, 4957, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 3839, 0, 0, 0⟩
          | 3 => some ⟨5000, 4682, 4664, 4664, 4650, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4979, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4997, 0, 0, 0, 0⟩
          | 2 => some ⟨4976, 4952, 5000, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4997, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4971, 4976, 0, 0, 0, 0⟩
          | 2 => some ⟨4998, 5000, 5000, 4924, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4976, 4952, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4998, 5000, 5000, 4924, 0, 0, 0⟩
          | 2 => some ⟨4979, 5000, 4990, 5000, 0, 0, 0⟩
          | 3 => some ⟨4908, 5000, 4894, 4894, 4959, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4997, 5000, 4979, 0, 0, 0⟩
          | 1 => some ⟨4955, 4983, 4953, 5000, 0, 0, 0⟩
          | 2 => some ⟨4996, 4994, 5000, 4973, 0, 0, 0⟩
          | 3 => some ⟨4975, 5000, 4948, 4926, 5000, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4955, 4983, 4953, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4895, 4957, 4946, 0, 0, 0⟩
          | 2 => some ⟨5000, 4962, 4969, 4951, 0, 0, 0⟩
          | 3 => some ⟨4988, 5000, 4887, 4983, 4910, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4996, 4994, 5000, 4973, 0, 0, 0⟩
          | 1 => some ⟨5000, 4962, 4969, 4951, 0, 0, 0⟩
          | 2 => some ⟨4908, 5000, 4886, 4790, 0, 0, 0⟩
          | 3 => some ⟨5000, 4937, 4880, 4732, 4804, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4975, 5000, 4948, 4926, 5000, 0, 0⟩
          | 1 => some ⟨4988, 5000, 4887, 4983, 4910, 0, 0⟩
          | 2 => some ⟨5000, 4937, 4880, 4732, 4804, 0, 0⟩
          | 3 => some ⟨5000, 4935, 4868, 5000, 4839, 0, 0⟩
          | 4 => some ⟨5000, 4861, 4620, 4726, 4726, 4623, 0⟩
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
          | 0 => some ⟨5000, 5000, 4995, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4994, 0, 0, 0, 0⟩
          | 2 => some ⟨4989, 4986, 5000, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4979, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4997, 0, 0, 0, 0⟩
          | 2 => some ⟨4976, 4952, 5000, 5000, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4997, 5000, 4979, 0, 0, 0⟩
          | 1 => some ⟨4955, 4983, 4953, 5000, 0, 0, 0⟩
          | 2 => some ⟨4996, 4994, 5000, 4973, 0, 0, 0⟩
          | 3 => some ⟨4975, 5000, 4948, 4926, 5000, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4994, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4743, 4723, 0, 0, 0, 0⟩
          | 2 => some ⟨5000, 4983, 5000, 4957, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4997, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 4971, 4976, 0, 0, 0, 0⟩
          | 2 => some ⟨4998, 5000, 5000, 4924, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4955, 4983, 4953, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4895, 4957, 4946, 0, 0, 0⟩
          | 2 => some ⟨5000, 4962, 4969, 4951, 0, 0, 0⟩
          | 3 => some ⟨4988, 5000, 4887, 4983, 4910, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4989, 4986, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4983, 5000, 4957, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 3839, 0, 0, 0⟩
          | 3 => some ⟨5000, 4682, 4664, 4664, 4650, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4976, 4952, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4998, 5000, 5000, 4924, 0, 0, 0⟩
          | 2 => some ⟨4979, 5000, 4990, 5000, 0, 0, 0⟩
          | 3 => some ⟨4908, 5000, 4894, 4894, 4959, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4996, 4994, 5000, 4973, 0, 0, 0⟩
          | 1 => some ⟨5000, 4962, 4969, 4951, 0, 0, 0⟩
          | 2 => some ⟨4908, 5000, 4886, 4790, 0, 0, 0⟩
          | 3 => some ⟨5000, 4937, 4880, 4732, 4804, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4975, 5000, 4926, 4948, 5000, 0, 0⟩
          | 1 => some ⟨4988, 5000, 4983, 4887, 4910, 0, 0⟩
          | 2 => some ⟨5000, 4935, 5000, 4868, 4839, 0, 0⟩
          | 3 => some ⟨5000, 4937, 4732, 4880, 4804, 0, 0⟩
          | 4 => some ⟨5000, 4861, 4726, 4620, 4726, 4623, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 1 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4971, 5000, 4976, 0, 0, 0, 0⟩
          | 1 => some ⟨4743, 5000, 4723, 0, 0, 0, 0⟩
          | 2 => some ⟨4895, 5000, 4957, 4946, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4997, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4994, 0, 0, 0, 0⟩
          | 2 => some ⟨4983, 4955, 4953, 5000, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4998, 5000, 4924, 0, 0, 0⟩
          | 1 => some ⟨4983, 5000, 5000, 4957, 0, 0, 0⟩
          | 2 => some ⟨4962, 5000, 4969, 4951, 0, 0, 0⟩
          | 3 => some ⟨5000, 4988, 4983, 4887, 4910, 0, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4997, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4994, 0, 0, 0, 0⟩
          | 2 => some ⟨4983, 4955, 4953, 5000, 0, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4979, 0, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 4995, 0, 0, 0, 0⟩
          | 2 => some ⟨4997, 5000, 5000, 4979, 0, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4952, 4976, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4986, 4989, 5000, 5000, 0, 0, 0⟩
          | 2 => some ⟨4994, 4996, 5000, 4973, 0, 0, 0⟩
          | 3 => some ⟨5000, 4975, 4926, 4948, 5000, 0, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4998, 5000, 4924, 0, 0, 0⟩
          | 1 => some ⟨4983, 5000, 5000, 4957, 0, 0, 0⟩
          | 2 => some ⟨4962, 5000, 4969, 4951, 0, 0, 0⟩
          | 3 => some ⟨5000, 4988, 4983, 4887, 4910, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4952, 4976, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4986, 4989, 5000, 5000, 0, 0, 0⟩
          | 2 => some ⟨4994, 4996, 5000, 4973, 0, 0, 0⟩
          | 3 => some ⟨5000, 4975, 4926, 4948, 5000, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 4979, 4990, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 5000, 3839, 0, 0, 0⟩
          | 2 => some ⟨5000, 4908, 4886, 4790, 0, 0, 0⟩
          | 3 => some ⟨4935, 5000, 5000, 4868, 4839, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4908, 4894, 4894, 4959, 0, 0⟩
          | 1 => some ⟨4682, 5000, 4664, 4664, 4650, 0, 0⟩
          | 2 => some ⟨4937, 5000, 4880, 4732, 4804, 0, 0⟩
          | 3 => some ⟨4937, 5000, 4732, 4880, 4804, 0, 0⟩
          | 4 => some ⟨4861, 5000, 4726, 4726, 4620, 4623, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | 2 =>
      match r3 with
      | 0 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨5000, 4980, 4980, 5000, 0, 0, 0⟩
          | 1 => some ⟨5000, 4990, 4954, 4968, 0, 0, 0⟩
          | 2 => some ⟨5000, 4954, 4990, 4968, 0, 0, 0⟩
          | 3 => some ⟨4954, 5000, 5000, 5000, 4920, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4995, 4993, 5000, 4957, 0, 0, 0⟩
          | 1 => some ⟨4987, 4957, 4990, 5000, 0, 0, 0⟩
          | 2 => some ⟨5000, 5000, 5000, 5000, 0, 0, 0⟩
          | 3 => some ⟨4956, 4986, 5000, 4844, 4916, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4957, 4990, 4987, 5000, 0, 0, 0⟩
          | 1 => some ⟨(-4302 : ℤ), (-4302 : ℤ), (-4302 : ℤ), (-5000 : ℤ), 0, 0, 0⟩
          | 2 => some ⟨4990, 4954, 5000, 4968, 0, 0, 0⟩
          | 3 => some ⟨4905, 4943, 4929, 4872, 5000, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4925, 5000, 5000, 4948, 4853, 0, 0⟩
          | 1 => some ⟨4929, 4905, 4943, 4872, 5000, 0, 0⟩
          | 2 => some ⟨4997, 4919, 4997, 5000, 5000, 0, 0⟩
          | 3 => some ⟨4904, 4905, 4980, 5000, 4857, 0, 0⟩
          | 4 => some ⟨4922, 4880, 5000, 4898, 4879, 4763, 0⟩
          | _ => none
        | _ => none
      | 1 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4957, 4987, 4990, 5000, 0, 0, 0⟩
          | 1 => some ⟨4990, 5000, 4954, 4968, 0, 0, 0⟩
          | 2 => some ⟨(-4302 : ℤ), (-4302 : ℤ), (-4302 : ℤ), (-5000 : ℤ), 0, 0, 0⟩
          | 3 => some ⟨4905, 4929, 4943, 4872, 5000, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨4993, 4995, 5000, 4957, 0, 0, 0⟩
          | 1 => some ⟨4980, 5000, 4980, 5000, 0, 0, 0⟩
          | 2 => some ⟨4990, 4957, 4987, 5000, 0, 0, 0⟩
          | 3 => some ⟨5000, 4925, 5000, 4948, 4853, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 5000, 0, 0, 0⟩
          | 1 => some ⟨4954, 5000, 4990, 4968, 0, 0, 0⟩
          | 2 => some ⟨4954, 4990, 5000, 4968, 0, 0, 0⟩
          | 3 => some ⟨4919, 4997, 4997, 5000, 5000, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨4986, 4956, 5000, 4844, 4916, 0, 0⟩
          | 1 => some ⟨5000, 4954, 5000, 5000, 4920, 0, 0⟩
          | 2 => some ⟨4943, 4905, 4929, 4872, 5000, 0, 0⟩
          | 3 => some ⟨4905, 4904, 4980, 5000, 4857, 0, 0⟩
          | 4 => some ⟨4880, 4922, 5000, 4879, 4898, 4763, 0⟩
          | _ => none
        | _ => none
      | 2 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4995, 5000, 4993, 4957, 0, 0, 0⟩
          | 1 => some ⟨5000, 5000, 5000, 5000, 0, 0, 0⟩
          | 2 => some ⟨4987, 4990, 4957, 5000, 0, 0, 0⟩
          | 3 => some ⟨4956, 5000, 4986, 4844, 4916, 0, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨(-4384 : ℤ), (-4384 : ℤ), (-4384 : ℤ), (-5000 : ℤ), 0, 0, 0⟩
          | 1 => some ⟨5000, 4995, 4993, 4957, 0, 0, 0⟩
          | 2 => some ⟨5000, 4993, 4995, 4957, 0, 0, 0⟩
          | 3 => some ⟨4977, 5000, 5000, 5000, 4915, 0, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4993, 5000, 4995, 4957, 0, 0, 0⟩
          | 1 => some ⟨4990, 4987, 4957, 5000, 0, 0, 0⟩
          | 2 => some ⟨4980, 4980, 5000, 5000, 0, 0, 0⟩
          | 3 => some ⟨5000, 5000, 4925, 4948, 4853, 0, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4977, 5000, 5000, 4915, 0, 0⟩
          | 1 => some ⟨5000, 4956, 4986, 4844, 4916, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4925, 4948, 4853, 0, 0⟩
          | 3 => some ⟨4911, 4911, 5000, 4873, 4738, 0, 0⟩
          | 4 => some ⟨5000, 5000, 5000, 4922, 4922, 4857, 0⟩
          | _ => none
        | _ => none
      | 3 =>
        match r4 with
        | 0 =>
          match r5 with
          | 0 => some ⟨4925, 5000, 5000, 4948, 4853, 0, 0⟩
          | 1 => some ⟨4997, 4997, 4919, 5000, 5000, 0, 0⟩
          | 2 => some ⟨4929, 4943, 4905, 4872, 5000, 0, 0⟩
          | 3 => some ⟨4904, 4980, 4905, 5000, 4857, 0, 0⟩
          | 4 => some ⟨4922, 5000, 4880, 4898, 4879, 4763, 0⟩
          | _ => none
        | 1 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 4977, 5000, 4915, 0, 0⟩
          | 1 => some ⟨5000, 4925, 5000, 4948, 4853, 0, 0⟩
          | 2 => some ⟨5000, 4986, 4956, 4844, 4916, 0, 0⟩
          | 3 => some ⟨4911, 5000, 4911, 4873, 4738, 0, 0⟩
          | 4 => some ⟨5000, 5000, 5000, 4922, 4922, 4857, 0⟩
          | _ => none
        | 2 =>
          match r5 with
          | 0 => some ⟨4986, 5000, 4956, 4844, 4916, 0, 0⟩
          | 1 => some ⟨4943, 4929, 4905, 4872, 5000, 0, 0⟩
          | 2 => some ⟨5000, 5000, 4954, 5000, 4920, 0, 0⟩
          | 3 => some ⟨4905, 4980, 4904, 5000, 4857, 0, 0⟩
          | 4 => some ⟨4880, 5000, 4922, 4879, 4898, 4763, 0⟩
          | _ => none
        | 3 =>
          match r5 with
          | 0 => some ⟨5000, 4911, 4911, 4873, 4738, 0, 0⟩
          | 1 => some ⟨4980, 4904, 4905, 5000, 4857, 0, 0⟩
          | 2 => some ⟨4980, 4905, 4904, 5000, 4857, 0, 0⟩
          | 3 => some ⟨5000, 5000, 5000, 5000, 4952, 0, 0⟩
          | 4 => some ⟨4880, 5000, 5000, 4932, 4855, 4820, 0⟩
          | _ => none
        | 4 =>
          match r5 with
          | 0 => some ⟨5000, 5000, 5000, 4922, 4922, 4857, 0⟩
          | 1 => some ⟨5000, 4922, 4880, 4898, 4879, 4763, 0⟩
          | 2 => some ⟨5000, 4880, 4922, 4879, 4898, 4763, 0⟩
          | 3 => some ⟨5000, 4880, 5000, 4932, 4855, 4820, 0⟩
          | 4 => some ⟨5000, 5000, 4880, 4855, 4932, 4820, 0⟩
          | _ => none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

private lemma cert_k4_m11_yS3 : checkYRowS3 yRow_k4_m11 = true := by decide +kernel

private def ws_k4_m11 : List ℤ := [20, 3, 6]

private def pack_k4_m11 : Pack5 := ⟨
  ⟨⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (12, [0, 2, 0])⟩, ⟨(0, []), (0, []), (0, []), (26, [1, 0, 1]), (32, [-1, -2, 0])⟩⟩,
  ⟨⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (6, [0, 0, -1])⟩, ⟨(0, []), (0, []), (0, []), (20, [-1, 0, 0]), (20, [1, 0, 0])⟩⟩,
  ⟨⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (107, [2, -1, 2])⟩, ⟨(0, []), (0, []), (0, []), (107, [-2, 1, -2]), (0, [])⟩⟩,
  ⟨⟨(0, []), (0, []), (0, []), (0, []), (12, [0, -2, 0])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (47, [1, 1, -2])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (26, [1, 0, 1])⟩, ⟨(0, []), (0, []), (0, []), (0, []), (0, [])⟩, ⟨(27, [0, 1, 2]), (32, [1, -2, 0]), (86, [-2, 0, -1]), (3, [0, 1, 0]), (0, [])⟩⟩,
  ⟨⟨(0, []), (0, []), (0, []), (86, [2, 0, -1]), (92, [-2, 2, 0])⟩, ⟨(0, []), (0, []), (0, []), (47, [-1, -1, 2]), (0, [])⟩, ⟨(0, []), (0, []), (0, []), (20, [-1, 0, 0]), (0, [])⟩, ⟨(27, [0, -1, -2]), (86, [-2, 0, 1]), (32, [1, 2, 0]), (3, [0, -1, 0]), (20, [-1, 0, 0])⟩, ⟨(0, []), (32, [1, 2, 0]), (32, [1, -2, 0]), (20, [1, 0, 0]), (0, [])⟩⟩
⟩

private lemma cert_k4_m11_ws_nonneg : ∀ w ∈ ws_k4_m11, (0 : ℤ) ≤ w := by decide +kernel

private lemma cert_k4_m11_pack_wf : packWf ws_k4_m11 pack_k4_m11 = true := by decide +kernel

private def k4_m11_ok (p : Pat5) : Bool :=
  if patHasK4Fast p then true
  else
    match balAB20Fast 11 yRow_k4_m11 p, rain5EvalPack 11 ws_k4_m11 pack_k4_m11 p with
    | (a20, b20), (s5, d4) =>
      let gv := a20 - s5
      let dv := b20 + d4
      intPos gv && intPos ((8 : ℤ) * gv - dv)

private lemma k4_m11_q0_c0 : (((pat5TreeToList orbitsTree7_q0).drop 0).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c1 : (((pat5TreeToList orbitsTree7_q0).drop 32).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c2 : (((pat5TreeToList orbitsTree7_q0).drop 64).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c3 : (((pat5TreeToList orbitsTree7_q0).drop 96).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c4 : (((pat5TreeToList orbitsTree7_q0).drop 128).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c5 : (((pat5TreeToList orbitsTree7_q0).drop 160).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c6 : (((pat5TreeToList orbitsTree7_q0).drop 192).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c7 : (((pat5TreeToList orbitsTree7_q0).drop 224).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c8 : (((pat5TreeToList orbitsTree7_q0).drop 256).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_c9 : (((pat5TreeToList orbitsTree7_q0).drop 288).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q0_len : (pat5TreeToList orbitsTree7_q0).length ≤ 320 := by decide +kernel
private lemma k4_m11_q0_ok : orbitsTree7_q0.all k4_m11_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q0 k4_m11_ok
    k4_m11_q0_c0 k4_m11_q0_c1 k4_m11_q0_c2 k4_m11_q0_c3 k4_m11_q0_c4 k4_m11_q0_c5 k4_m11_q0_c6 k4_m11_q0_c7 k4_m11_q0_c8 k4_m11_q0_c9 k4_m11_q0_len
private lemma k4_m11_q1_c0 : (((pat5TreeToList orbitsTree7_q1).drop 0).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c1 : (((pat5TreeToList orbitsTree7_q1).drop 32).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c2 : (((pat5TreeToList orbitsTree7_q1).drop 64).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c3 : (((pat5TreeToList orbitsTree7_q1).drop 96).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c4 : (((pat5TreeToList orbitsTree7_q1).drop 128).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c5 : (((pat5TreeToList orbitsTree7_q1).drop 160).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c6 : (((pat5TreeToList orbitsTree7_q1).drop 192).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c7 : (((pat5TreeToList orbitsTree7_q1).drop 224).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c8 : (((pat5TreeToList orbitsTree7_q1).drop 256).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_c9 : (((pat5TreeToList orbitsTree7_q1).drop 288).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q1_len : (pat5TreeToList orbitsTree7_q1).length ≤ 320 := by decide +kernel
private lemma k4_m11_q1_ok : orbitsTree7_q1.all k4_m11_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q1 k4_m11_ok
    k4_m11_q1_c0 k4_m11_q1_c1 k4_m11_q1_c2 k4_m11_q1_c3 k4_m11_q1_c4 k4_m11_q1_c5 k4_m11_q1_c6 k4_m11_q1_c7 k4_m11_q1_c8 k4_m11_q1_c9 k4_m11_q1_len
private lemma k4_m11_q2_c0 : (((pat5TreeToList orbitsTree7_q2).drop 0).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c1 : (((pat5TreeToList orbitsTree7_q2).drop 32).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c2 : (((pat5TreeToList orbitsTree7_q2).drop 64).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c3 : (((pat5TreeToList orbitsTree7_q2).drop 96).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c4 : (((pat5TreeToList orbitsTree7_q2).drop 128).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c5 : (((pat5TreeToList orbitsTree7_q2).drop 160).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c6 : (((pat5TreeToList orbitsTree7_q2).drop 192).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c7 : (((pat5TreeToList orbitsTree7_q2).drop 224).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c8 : (((pat5TreeToList orbitsTree7_q2).drop 256).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_c9 : (((pat5TreeToList orbitsTree7_q2).drop 288).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q2_len : (pat5TreeToList orbitsTree7_q2).length ≤ 320 := by decide +kernel
private lemma k4_m11_q2_ok : orbitsTree7_q2.all k4_m11_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q2 k4_m11_ok
    k4_m11_q2_c0 k4_m11_q2_c1 k4_m11_q2_c2 k4_m11_q2_c3 k4_m11_q2_c4 k4_m11_q2_c5 k4_m11_q2_c6 k4_m11_q2_c7 k4_m11_q2_c8 k4_m11_q2_c9 k4_m11_q2_len
private lemma k4_m11_q3_c0 : (((pat5TreeToList orbitsTree7_q3).drop 0).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c1 : (((pat5TreeToList orbitsTree7_q3).drop 32).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c2 : (((pat5TreeToList orbitsTree7_q3).drop 64).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c3 : (((pat5TreeToList orbitsTree7_q3).drop 96).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c4 : (((pat5TreeToList orbitsTree7_q3).drop 128).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c5 : (((pat5TreeToList orbitsTree7_q3).drop 160).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c6 : (((pat5TreeToList orbitsTree7_q3).drop 192).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c7 : (((pat5TreeToList orbitsTree7_q3).drop 224).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c8 : (((pat5TreeToList orbitsTree7_q3).drop 256).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_c9 : (((pat5TreeToList orbitsTree7_q3).drop 288).take 32).all k4_m11_ok = true := by decide +kernel
private lemma k4_m11_q3_len : (pat5TreeToList orbitsTree7_q3).length ≤ 320 := by decide +kernel
private lemma k4_m11_q3_ok : orbitsTree7_q3.all k4_m11_ok = true :=
  pat5Tree_all_of_chunks32 orbitsTree7_q3 k4_m11_ok
    k4_m11_q3_c0 k4_m11_q3_c1 k4_m11_q3_c2 k4_m11_q3_c3 k4_m11_q3_c4 k4_m11_q3_c5 k4_m11_q3_c6 k4_m11_q3_c7 k4_m11_q3_c8 k4_m11_q3_c9 k4_m11_q3_len
private lemma k4_m11_roots_ok : k4_m11_ok orbitsTree7_r = true ∧ k4_m11_ok orbitsTree7_rL = true ∧ k4_m11_ok orbitsTree7_rR = true := by decide +kernel
private lemma k4_m11_tree_ok : orbitsTree7.all k4_m11_ok = true := by
  unfold orbitsTree7 orbitsTree7_L orbitsTree7_R
  exact Pat5Tree.all_of_split k4_m11_roots_ok.1
    (Pat5Tree.all_of_split k4_m11_roots_ok.2.1 k4_m11_q0_ok k4_m11_q1_ok)
    (Pat5Tree.all_of_split k4_m11_roots_ok.2.2 k4_m11_q2_ok k4_m11_q3_ok)

/-- Pure-kernel proof: every balanced `11`-coloring of `K_{11t+1}` (`t ≥ 1`) contains a rainbow `K_4`. -/
theorem hasRainbow_K4_m11 {n t : ℕ} (c : BalancedColoring n 11 t)
    (hn : n = 11 * t + 1) (ht : 1 ≤ t) : HasRainbow c graphK4 :=
  hasRainbow_K4_of_rain5_cert c hn (by decide) ht (by decide) yRow_k4_m11 cert_k4_m11_yS3
    ws_k4_m11 pack_k4_m11 cert_k4_m11_ws_nonneg cert_k4_m11_pack_wf k4_m11_tree_ok

/-! ### Section K4-m10: Pure-Kernel Proof of `K_4` for `m = 10`, `t ≥ 1` (`19` 5-value cuts) -/

end Erdos811.K4Ge9
