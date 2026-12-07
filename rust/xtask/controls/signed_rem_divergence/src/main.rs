use signed_rem_divergence::bad_rem;

fn main() {
    let a = std::hint::black_box(i8::MIN);
    let b = std::hint::black_box(-1_i8);
    let out = bad_rem(a, b);
    println!("{out}");
}
