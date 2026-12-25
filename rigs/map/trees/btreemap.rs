use std::collections::BTreeMap;
fn key(i:u32)->u32{let mut x=i.wrapping_mul(2654435761);x=(x^x>>15).wrapping_mul(2246822507);x=(x^x>>13).wrapping_mul(3266489909);x^x>>16}
fn other(i:u32,n:u32)->u32{(i as u64*7919%n as u64) as u32}
fn main(){let mut s=String::new();std::io::stdin().read_line(&mut s).unwrap();let v:Vec<u32>=s.split_whitespace().map(|x|x.parse().unwrap()).collect();let(n,p)=(v[0],v[1]);
let mut m:BTreeMap<u32,u32>=BTreeMap::new();for i in 0..n{m.insert(key(i),i);}
if p>=1{let mut h=0u32;for i in 0..n{if m.contains_key(&key(other(i,n))){h+=1}}print!("{}",h);}
if p>=2{for i in 0..n{m.remove(&key(other(i,n)));}}
print!("{:02}",m.len());std::mem::forget(m);}
