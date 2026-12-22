plans={
 'm5':dict(minimum=5,miss=13,params={7:2,11:3,19:6}),
 'm7':dict(minimum=7,miss=23,params={7:2,11:3,13:4,19:6}),
 'm9':dict(minimum=9,params={7:2}),
 'm911':dict(minimum=9,excluded=[11],params={7:2}),

 'm921':dict(minimum=9,params={7:1}),
}

plans.update({
  'm749':dict(minimum=7,square=7,params={7:2,11:3,19:6}),
  'm9121':dict(minimum=9,square=11,params={7:2}),
  'm9169':dict(minimum=9,square=13,params={7:2}),
  'm9125':dict(minimum=9,params={7:2}),
  'm9243':dict(minimum=9,params={7:2}),
})

plans['m9p61']=dict(minimum=9,drop=61,params={7:2})

plans['tf5_24']=dict(minimum=5,count=24,params={7:2,11:3,19:6})
plans['tf7_64']=dict(minimum=7,count=64,params={7:2,11:3,19:6})
plans['tf9_300']=dict(minimum=9,count=300,params={7:2})

plans['m913']=dict(minimum=9,excluded=[13],params={7:2})
plans['m91719']=dict(minimum=9,excluded=[17,19],params={7:2})
